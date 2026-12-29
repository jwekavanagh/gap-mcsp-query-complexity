# Tight Randomized Query Complexity of Gap-MCSP at Exponential Thresholds

**James W. E. Kavanagh** · Preprint and Lean 4 verification · v1.0.0 · 29 December 2026

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.gap-mcsp-randomized-query-complexity) · [DOI: 10.83249/9en6-ez80](https://doi.org/10.83249/9en6-ez80) · [Citation](#citation)

[Paper](Query.pdf) · [LaTeX](Query.tex) · [References](references.tex) · [Release](https://github.com/jwekavanagh/gap-mcsp-query-complexity/releases/tag/v1.0.0) · [Proof correspondence](CORRESPONDENCE.md)

## How many truth-table bits are needed?

Given bit access to a Boolean truth table of length $D=2^n$, distinguish minimum circuit size at most $L$ from minimum size at least $U$. For fixed $0<\alpha<\beta<1$ and $2^{\alpha n}\le L<U\le 2^{\beta n}$, the randomized query complexity at error $1/4$ is

$$\Theta(DL/U).$$

The lower bound allows adaptive queries and worst-input expected cost. A nonadaptive algorithm makes $O(DL/U)$ probes on every run, accepts every YES input and has NO error at most $2^{-2^{\tau n}}$ for any fixed $0<\tau<\alpha$. In the reverse direction, perfect NO rejection with positive YES success forces nearly the full table in worst-case cost. With YES success at least $p$, the optimal worst-input expected cost is $(p+o(1))D$ for fixed $0<p\le 1$.

Computation between queries is free. The consistency test can enumerate circuits. The bounds concern information access and give no efficient running-time guarantee.

## Principal Lean results

All theorem names below are in `Research.Query`.

| Statement | Lean source |
|---|---|
| Adaptive expected lower bound and small-error nonadaptive upper bound | [tight](Research/Tight.lean#L14) |
| Infima for both access and cost conventions, including perfect YES acceptance | [four_costs](Research/Optimum.lean#L17) |
| Order $D/n$ at both Oliveira–Pich–Santhanam threshold roundings | [ops](Research/OPS.lean#L5) |
| Perfect NO rejection | [complementary](Research/OneSided.lean#L248) |
| Exact correctness | [zero_error](Research/ZeroError.lean#L8) |

The formal model uses finite probability laws on decision trees. The paper explains the reduction from almost surely terminating procedures. The [correspondence report](CORRESPONDENCE.md) describes the different circuit constructions and parameter choices used in Lean.

## Reproduction on Windows x86-64

Use the [standalone archive](https://github.com/jwekavanagh/gap-mcsp-query-complexity/releases/download/v1.0.0/gap-mcsp-query-complexity-v1.0.0.zip) or a clean checkout of tag `v1.0.0`. Install Git, Python 3.14 and Elan. The pinned toolchain is Lean 4.37.0-rc1. From the package root in PowerShell, run

```powershell
python -B check.py
elan toolchain install leanprover/lean4:v4.37.0-rc1
python -B fetch.py
python -B replay.py replay1
```

The first command checks [SHA256SUMS](SHA256SUMS). The bootstrap requires network access and a fresh packages directory. It fetches the [locked revisions](lake-manifest.json) and prebuilt dependency objects. To reuse a compatible cache, skip `fetch.py` and set `MCSP_PACKAGES` to the absolute path of its Lake packages directory. Use a new output directory for each run. Run only one verification at a time across checkouts.

The runner builds all 49 project modules in a fresh temporary directory, compares [source hashes](reference/source-sha256.json) and [117 named axiom reports](reference/audit.json), and runs [Audit.lean](Audit.lean). The [reference traversal](reference/closure.stdout) visits 30,203 declarations from 857 project constants. The only axioms found are `propext`, `Classical.choice` and `Quot.sound`. The installed tools, host and cached dependencies are trusted. The [guard records](reference/guards.json) cover the individual builds and closure traversal.

The Windows runner uses one Lean thread, a 5 GiB job commit limit with a stop at 97%, a 3 GiB reserve for both physical memory and commit, and 1,800 seconds per job. A stopped run is incomplete. Retain its logs, free resources and retry with a new output directory.

To rebuild the paper, use a separate copy with Tectonic installed. The first build may download TeX resources.

```powershell
$env:SOURCE_DATE_EPOCH = "1798502400"
tectonic --keep-logs Query.tex
```

This replaces the PDF in that copy. Different tool versions or fonts may change its bytes.

## Citation

Cite the preprint for the mathematical results. For the verification software, see [CITATION.cff](CITATION.cff).

```bibtex
@misc{kavanagh2026gapmcsp,
  author = {Kavanagh, James W. E.},
  title = {{Tight Randomized Query Complexity of Gap-MCSP at Exponential Thresholds}},
  year = {2026},
  publisher = {alphaXiv},
  note = {Preprint},
  doi = {10.83249/9en6-ez80},
  url = {https://www.alphaxiv.org/abs/2612.gap-mcsp-randomized-query-complexity}
}
```

## Licensing and disclosure

The paper and its TeX sources use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The verification package uses [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. OpenAI Codex contributed to the mathematical development, writing, Lean proofs and checks. The preprint makes no claim of human peer review.
