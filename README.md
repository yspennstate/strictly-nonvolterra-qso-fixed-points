# Fixed points of strictly non-Volterra quadratic stochastic operators in four or more types

Zenodo: [doi:10.5281/zenodo.23329730](https://doi.org/10.5281/zenodo.23329730) (all versions).

DOI: [10.13140/rg.2.2.19892.21121](https://doi.org/10.13140/rg.2.2.19892.21121)

[Yitzchak Shmalo](https://yspennstate.github.io/) · September 2026 · [Read the paper](paper/qso_fixed_points.pdf) · [LaTeX source](paper/qso_fixed_points.tex)

**Every strictly non-Volterra quadratic stochastic operator on four types has exactly one fixed point.** Section 6 proves uniqueness even when some permitted coefficients vanish. The proof bounds each fixed-point coordinate by $(3-\sqrt{5})/2$ and controls the mass transferred between two pairs of types.

The paper addresses the fixed-point clauses of Problem 11 in Ganikhodzhaev and Rozikov, *Quadratic stochastic operators: results and open problems* (2009). A strictly non-Volterra operator assigns zero probability to offspring inheriting either parent’s type.

| Number of types | What can happen |
| --- | --- |
| Three | Rozikov and Zhamilov proved that every such operator has a unique fixed point and that this point is never attractive. |
| Four | The fixed point is always unique. It can be attractive, as in the equiprobable family of Jamilov, Ladra and Mukhitdinov. |
| Five | Jamilov’s five-type example has two fixed points. Section 4 places it in a family of operators with exactly two fixed points. |
| Six or more | Two disjoint invariant triples yield distinct fixed points. Section 5 gives a six-type example with a whole segment of fixed points. |

Brouwer’s theorem supplies existence. The [Lean proof of four-type uniqueness](lean/QSOFourTypeUnique.lean) checks that any two simplex fixed points coincide. The [build log](lean/build_four_type.log) records the result and its axiom dependencies. The paper’s open questions concern cycles and the maximum number of isolated fixed points.

## Files

- [Numerical companion](numerics/qso_fixed_points.py) and [results](numerics/results.md). These cover the five-type example, its exact fixed points, the equiprobable family, and numerical tests on four to six types. The [figures](figures/) show the computed counts.
- [Lean checks](lean/QSOFixedPoints.lean) and [axiom report](lean/build_and_axioms.log). These cover selected operator identities, invariant faces, example fixed points and spectra. The four-type uniqueness proof is in the separate file linked above.
- [Lean version](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json).

## Reproduction

Run `python numerics/qso_fixed_points.py` with NumPy, SymPy and Matplotlib installed. To check the Lean proofs, place both `.lean` files in a Lake project with the pinned Mathlib dependency. Run `lake env lean QSOFixedPoints.lean` and `lake env lean QSOFourTypeUnique.lean`.
