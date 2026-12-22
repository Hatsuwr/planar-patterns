# Verification guide

[Paper](paper/v1/main.pdf) · [Proof guide](lean/README.md) · [Statements](verification/entry-points.txt) · [Axiom report](verification/lean-audit.txt)

**Both main theorems proved.** Lean proves both main theorems, including the existence of a normalization, the exact field degree parameter, the one-point intersection bound and a host of every sufficiently large prescribed size.

The formal result normalized_rate starts from two or more points and the collinearity assumption. It constructs a directly similar normalization and identifies the natural parameter with Algebra.trdeg of its real coordinate field. The proof selects the finite basis internally. The more general quantitative theorem also accepts independent parameters supplied by the reader.

The paper also discusses changing the normalizing pair, simultaneous copies of several shapes and a symmetry index. Those additional arguments are outside the formal statements. The lower bound allows the proportion of usable point pairs to tend to zero.

## Reproduce the Lean build

This version pins Lean 4.19.0 (commit `6caaee842e94`) and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source set contains 1 local module, 113 axiom reports and 113 distinct declarations with axiom reports. The count of reports includes repeat checks. Each checked declaration uses at most the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The statement of a conditional theorem still includes all its hypotheses.

From the repository root on a machine with Python 3.10 or later, Bash, Git, Lean and Lake, run

```sh
python3 -B verification/check.py --sources
bash verification/check.sh
```

The source check uses only the standard library. It verifies the file digests, dependency pins, import graph, entry points and report counts. The shell script downloads any missing dependencies through Lake, checks the pinned revisions, then runs [rebuild.py](verification/rebuild.py). The script compiles the local modules in dependency order, starting with no local compiled objects. It rejects compiler warnings, missing reports or any difference in the names or sets of axioms reported. Logs go to `build-logs/`. The [workflow](.github/workflows/verify.yml) specifies the same procedure for a clean checkout.

For a direct build of the standalone Lean archive, extract it, enter the directory containing `lean-toolchain` and run

```sh
lake exe cache get
lake build Proofs
lake env lean -s65536 Proofs.lean
```

The final command prints the principal statements. See the [source index](lean/Proofs.lean) and compare its hypotheses with the paper.

## Exact computation

The exact Gaussian integer example enumerates 24 distinct squares on 60 points. It checks the line directions, the four slice sizes 6, 6, 24 and 24, and intersections between selected copies. The separate progression example has maximum collinearity four.

```sh
python3 -B verification/check.py --checks
```

Use the Python standard library with assertions enabled. The [programs](checks/README.md) and [reference output](verification/checks-audit.txt) are separate from the Lean proof.

## Check the named release files

Place the named downloads and their `SHA256SUMS` together. With this version of the repository, replace `PATH_TO_DOWNLOADS` with their directory.

```sh
python3 -B verification/check.py --assets PATH_TO_DOWNLOADS
```

The [source map](SOURCE_PROVENANCE.json) lists each archive member and its counterpart in this repository. The checker compares their bytes without extracting untrusted paths. The repository file inventory is in [RELEASE_SHA256SUMS](RELEASE_SHA256SUMS). Reproducing these checks does not establish historical priority or human peer review.
