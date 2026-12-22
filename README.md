# Many similar copies of a planar pattern with bounded collinearity

[Paper](paper/v1/main.pdf) · [LaTeX](paper/v1/main.tex) · [Main Lean statement](lean/Proofs.lean#L970) · [Verification](VERIFICATION_STATUS.md) · [Exact checks](checks/README.md) · [Release v1.0.0](https://github.com/Hatsuwr/planar-patterns/releases/tag/v1.0.0)

[![Verify the proofs](https://github.com/Hatsuwr/planar-patterns/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Hatsuwr/planar-patterns/actions/workflows/verify.yml)

**David LaPierre** · [ORCID](https://orcid.org/0009-0008-7307-922X) · [Research contributions and AI review](PROVENANCE.md)

How many squares can a set of points contain if no three of the points lie on a line? The same question makes sense for any fixed shape and any fixed limit on the number of collinear points.

## The result

Fix an integer $m\ge3$ and a finite planar pattern with at least three points and no $m$ collinear. For every $\varepsilon>0$ and every sufficiently large $n$, there is a set of exactly $n$ points obeying the same restriction and containing at least $n^{2-\varepsilon}$ distinct copies. The copies use translations, rotations and uniform scaling. Any two selected copies share at most one point.

Normalize two points to 0 and 1 and take the field generated over the rationals by all real and imaginary coordinates. If its transcendence degree is $t$, the sharper lower bound for the number of copies is

$$
n^2\exp\!\left(-K(\log n)^{(t+1)/(t+2)}\right).
$$

When the normalized coordinates are algebraic, the exponent on the logarithm is $1/2$. The example in the paper has exactly 24 squares among 60 points with no three collinear.

## What Lean proves

Lean proves both main theorems, including the existence of a normalization, the exact field degree parameter, the one-point intersection bound and a host of every sufficiently large prescribed size.

The paper also discusses changing the normalizing pair, simultaneous copies of several shapes and a symmetry index. Those additional arguments are outside the formal statements. The lower bound allows the proportion of usable point pairs to tend to zero.

| Result | Lean statement | What to inspect |
| --- | --- | --- |
| Theorem 1 | [`PlanarPatterns.conjecture_one`](lean/Proofs.lean#L970) | The fixed-cap statement for every positive exponent loss. |
| Theorem 2 | [`PlanarPatterns.normalized_rate`](lean/Proofs.lean#L2318) | Construction from the original pattern, with the actual transcendence degree. |
| Theorem 2 | [`PlanarPatterns.trdeg_rate`](lean/Proofs.lean#L2308) | Quantitative result for a supplied normalization with the transfer property. |
| Field argument | [`PlanarPatterns.finite_basis`](lean/Proofs.lean#L2251) | A finite transcendence basis chosen from the generators. |
| Algebraic case | [`PlanarPatterns.algebraic_rate`](lean/Proofs.lean#L1579) | The square-root logarithmic loss for algebraic coordinates. |
| General formulation | [`PlanarPatterns.quantitative`](lean/Proofs.lean#L2166) | An independent tuple over whose field all coordinates are algebraic. |

Read the [selected statements as printed by Lean](verification/entry-points.txt) alongside the [full axiom report](verification/lean-audit.txt). The [proof project](lean/README.md) includes the dependency pins and build instructions.

The exact Gaussian integer example enumerates 24 distinct squares on 60 points. It checks the line directions, the four slice sizes 6, 6, 24 and 24, and intersections between selected copies. The separate progression example has maximum collinearity four. See [the reference output](verification/checks-audit.txt).

## Reproduce the checks

From a clean checkout, use Python 3.10 or later, Bash, Git and Lean 4.19.0 with Lake.

```sh
python3 -B verification/check.py --checks
bash verification/check.sh
```

The first command runs offline. The second prepares the pinned dependencies, builds the local proof modules in a fresh directory and compares the axiom reports. The [verification guide](VERIFICATION_STATUS.md) explains how to check an individual release.

## Citation and reuse

David LaPierre, *Many similar copies of a planar pattern with bounded collinearity* (2026), proof version 1.0.0. [Citation metadata](CITATION.cff) · [Archive map](SOURCE_PROVENANCE.json)

Code and build instructions use [MIT](LICENSE). The paper and original mathematical exposition use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [license scope](LICENSE_SCOPE.md).
