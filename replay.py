"""Isolated Windows replay. Guard, lock and axiom parser from the canonical runner."""
from contextlib import contextmanager
from tempfile import TemporaryDirectory
from pathlib import Path
import argparse, ctypes as C, ctypes.wintypes as W, datetime, hashlib, json, os, re, shutil, subprocess, sys, time
GIB=1024**3
ALLOWED={'propext','Classical.choice','Quot.sound'}

def atomic_json(p,v):
    t=p.with_suffix(p.suffix+'.tmp'); t.write_text(json.dumps(v,indent=2),encoding='utf-8')
    for attempt in range(51):
        try:
            os.replace(t, p)
            return
        except PermissionError:
            if attempt == 50:
                raise
            time.sleep(0.1)
# Windows Job Object: enforce aggregate job commit limit, terminate entire job on close.
class BasicLimit(C.Structure):
    _fields_=[('PerProcessUserTimeLimit',C.c_longlong),('PerJobUserTimeLimit',C.c_longlong),('LimitFlags',W.DWORD),('MinimumWorkingSetSize',C.c_size_t),('MaximumWorkingSetSize',C.c_size_t),('ActiveProcessLimit',W.DWORD),('Affinity',C.c_size_t),('PriorityClass',W.DWORD),('SchedulingClass',W.DWORD)]
class IOCounters(C.Structure):
    _fields_=[(x,C.c_ulonglong) for x in ('ReadOperationCount','WriteOperationCount','OtherOperationCount','ReadTransferCount','WriteTransferCount','OtherTransferCount')]
class ExtendedLimit(C.Structure):
    _fields_=[('BasicLimitInformation',BasicLimit),('IoInfo',IOCounters),('ProcessMemoryLimit',C.c_size_t),('JobMemoryLimit',C.c_size_t),('PeakProcessMemoryUsed',C.c_size_t),('PeakJobMemoryUsed',C.c_size_t)]
class MemoryStatus(C.Structure):
    _fields_=[('dwLength',W.DWORD),('dwMemoryLoad',W.DWORD)]+[(x,C.c_ulonglong) for x in ('ullTotalPhys','ullAvailPhys','ullTotalPageFile','ullAvailPageFile','ullTotalVirtual','ullAvailVirtual','ullAvailExtendedVirtual')]
class Job:
    def __init__(self,limit):
        k=self.k=C.WinDLL('kernel32',use_last_error=True)
        k.CreateJobObjectW.argtypes=[C.c_void_p,W.LPCWSTR]; k.CreateJobObjectW.restype=W.HANDLE
        k.SetInformationJobObject.argtypes=[W.HANDLE,C.c_int,C.c_void_p,W.DWORD]; k.SetInformationJobObject.restype=W.BOOL
        k.QueryInformationJobObject.argtypes=[W.HANDLE,C.c_int,C.c_void_p,W.DWORD,C.c_void_p]; k.QueryInformationJobObject.restype=W.BOOL
        k.AssignProcessToJobObject.argtypes=[W.HANDLE,W.HANDLE]; k.AssignProcessToJobObject.restype=W.BOOL
        k.TerminateJobObject.argtypes=[W.HANDLE,W.UINT]; k.TerminateJobObject.restype=W.BOOL
        k.CloseHandle.argtypes=[W.HANDLE]; k.CloseHandle.restype=W.BOOL
        self.h=k.CreateJobObjectW(None,None)
        if not self.h: raise C.WinError(C.get_last_error())
        lim=ExtendedLimit(); lim.BasicLimitInformation.LimitFlags=0x2000|0x200 # KILL_ON_JOB_CLOSE | JOB_MEMORY
        lim.JobMemoryLimit=int(limit)
        try:
            if not k.SetInformationJobObject(self.h,9,C.byref(lim),C.sizeof(lim)): raise C.WinError(C.get_last_error())
        except BaseException: self.close(); raise
    def assign(self,p):
        if not self.k.AssignProcessToJobObject(self.h,int(p._handle)): raise C.WinError(C.get_last_error())
    def peak(self):
        info=ExtendedLimit()
        if not self.k.QueryInformationJobObject(self.h,9,C.byref(info),C.sizeof(info),None): raise C.WinError(C.get_last_error())
        return int(info.PeakJobMemoryUsed)
    def close(self):
        if self.h:
            self.k.CloseHandle(self.h); self.h=None
    def kill(self):
        if self.h: self.k.TerminateJobObject(self.h,1)

def mem_status():
    m=MemoryStatus(); m.dwLength=C.sizeof(m)
    k=C.WinDLL('kernel32',use_last_error=True); k.GlobalMemoryStatusEx.argtypes=[C.POINTER(MemoryStatus)]; k.GlobalMemoryStatusEx.restype=W.BOOL
    if not k.GlobalMemoryStatusEx(C.byref(m)): raise C.WinError(C.get_last_error())
    return m.ullAvailPhys,m.ullAvailPageFile

def audit_text(s):
    if re.search(r'\bsorryAx\b|declaration uses [\x60\'\"]?sorry\b',s,re.I): raise ValueError('Unacceptable sorry dependency or declaration')
    results={}
    for m in re.finditer(r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s,re.S):
        ax=set(x.strip() for x in (m.group(3) or '').split(',') if x.strip()); bad=ax-ALLOWED
        if bad: raise ValueError(f'Unexpected axioms in {m.group(1)}: {bad}')
        results[m.group(1)]=sorted(ax)
    return results

def invoke(work, name, command, seconds, records):
    lowest = min(mem_status())
    if lowest < 3 * GIB:
        raise RuntimeError(f"Insufficient physical memory or commit for {name}")
    stdout = work / f"{name}.stdout"
    stderr = work / f"{name}.stderr"
    job = Job(5 * GIB)
    start = time.monotonic()
    reason = None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            proc = subprocess.Popen(command, cwd=ROOT, stdout=out, stderr=err,
                                    env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
            try:
                job.assign(proc)
            except OSError:
                proc.kill()
                proc.wait()
                raise
            while proc.poll() is None:
                lowest = min(lowest, *mem_status())
                if lowest < 3 * GIB or job.peak() >= 0.97 * 5 * GIB:
                    reason = "memory"
                elif time.monotonic() - start >= seconds:
                    reason = "wall time"
                if reason:
                    job.kill()
                    proc.wait()
                    break
                time.sleep(0.2)
        records[name] = {"exit_code": proc.returncode, "stop_reason": reason,
                         "elapsed_seconds": round(time.monotonic() - start, 2),
                         "peak_job_commit_gib": round(job.peak() / GIB, 3),
                         "minimum_available_gib": round(lowest / GIB, 3)}
        atomic_json(work / "guards.json", records)
    finally:
        job.close()
    if proc.returncode or reason:
        raise RuntimeError(f"Replay {name} failed. See {stdout} and {stderr}")
    print(name, records[name], flush=True)
    return stdout



ROOT=Path(__file__).resolve().parent
@contextmanager
def exclusive_verification():
    import msvcrt

    cache = ROOT / ".lake"
    cache.mkdir(exist_ok=True)
    with (cache / "rc1-verification.lock").open("a+b") as lock:
        lock.seek(0)
        try:
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        except OSError as error:
            raise SystemExit("Another unified verification job is running") from error
        try:
            yield
        finally:
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)


ORDER={
    "Loads": "Research/Loads.lean",
    "Collisions": "Research/Collisions.lean",
    "circuits": "Research/Foundations/B2.lean",
    "probe": "Research/Probe.lean",
    "Model": "Research/Model.lean",
    "Access": "Research/Access.lean",
    "Assembly": "Research/Assembly.lean",
    "Rounds": "Research/Rounds.lean",
    "Directed": "Research/Directed.lean",
    "Bounds": "Research/Bounds.lean",
    "Count": "Research/Count.lean",
    "Bank": "Research/Bank.lean",
    "Lookup": "Research/Lookup.lean",
    "Bucket": "Research/Bucket.lean",
    "Uniform": "Research/Uniform.lean",
    "Polynomial": "Research/Polynomial.lean",
    "Coordinates": "Research/Coordinates.lean",
    "Arithmetic": "Research/Arithmetic.lean",
    "Split": "Research/Split.lean",
    "Cap": "Research/Cap.lean",
    "Mix": "Research/Mix.lean",
    "Hidden": "Research/Hidden.lean",
    "LoadLaw": "Research/LoadLaw.lean",
    "Overflow": "Research/Overflow.lean",
    "Lower": "Research/Lower.lean",
    "Physical": "Research/Physical.lean",
    "OneSided": "Research/OneSided.lean",
    "Penalty": "Research/Penalty.lean",
    "Dimensions": "Research/Dimensions.lean",
    "BinaryField": "Research/BinaryField.lean",
    "Coding": "Research/Coding.lean",
    "Adaptive": "Research/Adaptive.lean",
    "Pairs": "Research/Pairs.lean",
    "Cells": "Research/Cells.lean",
    "Concentration": "Research/Concentration.lean",
    "Membership": "Research/Membership.lean",
    "Repair": "Research/Repair.lean",
    "Shrink": "Research/Shrink.lean",
    "Dense": "Research/Dense.lean",
    "Exponents": "Research/Exponents.lean",
    "Retain": "Research/Retain.lean",
    "FiniteUpper": "Research/FiniteUpper.lean",
    "UpperDimensions": "Research/UpperDimensions.lean",
    "UniformUpper": "Research/UniformUpper.lean",
    "Tight": "Research/Tight.lean",
    "Optimum": "Research/Optimum.lean",
    "Rounding": "Research/Rounding.lean",
    "OPS": "Research/OPS.lean",
    "ZeroError": "Research/ZeroError.lean"
}

def main():
    def load(name):
        return json.loads((ROOT/'reference'/name).read_bytes())
    expected=load('audit.json')
    hashes=load('source-sha256.json')
    def check():
        if set(ORDER.values())!=set(hashes):
            raise SystemExit('Source inventory mismatch')
        for rel,digest in hashes.items():
            if hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()!=digest:
                raise SystemExit('Source mismatch '+rel)
    check()
    output=Path(sys.argv[1]).resolve()
    lean=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())/'bin'/'lean.exe'
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    if version!=expected['toolchain']:
        raise SystemExit('Toolchain mismatch')
    def dependency_state():
        manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
        result = {}
        paths = []
        for p in manifest["packages"]:
            location = Path(os.environ.get("MCSP_PACKAGES", ROOT / manifest["packagesDir"])) / p["name"]
            rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=location, text=True).strip()
            if rev != p["rev"]:
                raise SystemExit("Unexpected dependency revision: " + p["name"])
            if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=location, text=True).strip():
                raise SystemExit("Tracked dependency changes: " + p["name"])
            result[p["name"]] = rev
            # Lake pins Cli transitively, but the proof imports none of its modules.
            # Mathlib's cache does not provide a Cli build directory.
            if p["name"] == "Cli":
                continue
            cache = location / ".lake/build/lib/lean"
            if not cache.is_dir():
                raise SystemExit("Missing pinned dependency build cache: " + str(cache))
            paths.append(str(cache))
        return result, paths

    deps, paths=dependency_state()
    if deps!=load('dependency-revisions.json'):
        raise SystemExit('Dependency mismatch')
    output.mkdir(parents=True,exist_ok=False)
    records, audited={},{}
    with TemporaryDirectory(dir=ROOT/'.lake') as tmp:
        os.environ['LEAN_PATH']=os.pathsep.join([tmp,*paths])
        for name,path in ORDER.items():
            obj=Path(tmp)/Path(path).with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            try:
                log=invoke(output,name,[str(lean),'--threads=1','-o',str(obj),str(ROOT/path)],1800,records)
            except Exception:
                for suffix in [name+'.stdout',name+'.stderr','guards.json']:
                    file=output/suffix
                    if file.exists(): print(file.read_text(encoding='utf8',errors='replace'))
                raise
            report=audit_text(log.read_text(encoding='utf8'))
            if not report or audited.keys() & report.keys():
                raise SystemExit('Missing or duplicate declaration in '+name)
            audited.update(report)
        try:
            invoke(output, "closure", [str(lean), "--threads=1", str(ROOT/"Audit.lean")], 1800, records)
        except Exception:
            for suffix in ["closure.stdout", "closure.stderr", "guards.json"]:
                file = output / suffix
                if file.exists():
                    print(file.read_text(encoding="utf8", errors="replace"))
            raise
    check()
    if dependency_state()[0]!=deps or audited!=expected['axioms']:
        raise SystemExit('Replay mismatch')
    atomic_json(output/'audit.json',dict(toolchain=version,axioms=audited))
    atomic_json(output/'source-sha256.json',hashes)
    print('Checked',len(audited),'declarations in',len(ORDER),'modules.')

if __name__=='__main__':
    if len(sys.argv)!=2: raise SystemExit('Usage: python replay.py FRESH_DIRECTORY')
    with exclusive_verification():
        main()





