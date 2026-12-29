from pathlib import Path
from hashlib import sha256
import sys
root = Path(__file__).resolve().parent
entries = {}
for line in (root / "SHA256SUMS").read_text(encoding="utf8").splitlines():
    digest, rel = line.split("  ", 1)
    path = (root / rel).resolve()
    if not path.is_relative_to(root) or rel in entries:
        sys.exit("Invalid inventory path " + rel)
    if sha256(path.read_bytes()).hexdigest() != digest:
        sys.exit("Mismatch " + rel)
    entries[rel] = digest
if not entries:
    sys.exit("Empty manifest")
for path in root.rglob("*"):
    rel = path.relative_to(root)
    if rel.parts[0] in {".git",".lake","__pycache__"} or rel.parts[0].startswith("replay") and path.parts[len(root.parts)] != "replay.py" and len(rel.parts)>1:
        continue
    if path.is_file() and rel.as_posix() not in entries and rel.as_posix() not in {"SHA256SUMS","Query.log"}:
        sys.exit("Unexpected file " + str(rel))
print("Verified",len(entries),"files")
