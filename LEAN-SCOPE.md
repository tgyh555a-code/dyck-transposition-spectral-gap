# Lean 验证范围 / Lean verification scope

## Reproduced

A fresh temporary-directory build succeeded on 2026-12-13 at 13:37 UTC. The review-package Lean sources were independently rebuilt from an extraction at 14:28 UTC. The GitHub staging directory received a fresh clean build at 14:44 UTC, recorded in LEAN-REPORT.txt. Documentation and evidence files were revised afterward, without changing the checked program sources. All runs used:

- Lean 4.19.0, commit `6caaee842e94`
- Mathlib 4.19.0, using the local pinned source tree
- `-DwarningAsError=true`
- 8 source modules, 22 printed axiom reports
- only Mathlib's standard axioms `propext`, `Classical.choice`, `Quot.sound`
- no `sorry`, `admit`, custom `axiom`, or `native_decide` in the checked modules.

Run:

```powershell
python -B verify_lean.py --mathlib PATH_TO_MATHLIB_CHECKOUT
```

The verifier copies source files to a new temporary directory, compiles the ordered module list without using local project oleans, checks every printed axiom report and writes `LEAN-REPORT.txt`. The second run also executed after extracting the distributed ZIP. See `LEAN-EXTRACTED.txt`.

## Checked statements

| Module | Verified result |
| --- | --- |
| `Covariance.lean` | Scalar square completion and a weighted Cauchy propagation lemma. |
| `Scalar.lean` | Rank-two algebraic bound, the bound `Y(a,r)<1`, and the recursion inequality throughout `a≥5, r≥3`. |
| `Boundary.lean` | The `a=4, r≥8` formula and polynomial inequality. |
| `AllSteps.lean` | Assigns all exceptional rational parameters and proves the discrete scalar recursion wherever required. |
| `Coefficients.lean` | Mean identities and the three algebraic coefficients of the recursion. |
| `Transfer.lean` | Propagates an energy and covariance estimate when the layer decomposition inputs are supplied. |
| `Stars.lean` | Proves the weighted clique-star energy inequality for an abstract finite star family. |
| `Induction.lean` | An abstract double induction, **conditional on an `Inputs M` structure**. |

## Important boundary

The final theorem in `Induction.lean` is `conditionalInduction`, not an unconditional theorem for Dyck paths. It assumes a graph predicate `M` satisfies explicit `Inputs` covering low ranks, rank-two Poisson witnesses, all three exceptional matrices, the two-slot cloning decomposition, and every one-slot layer decomposition. The proof files do **not** yet define the concrete graph (G(a,r)) in Lean or construct this `Inputs M) instance.

The three exception matrices were checked independently by `certificate.py` using exact integer arithmetic. That Python check is not a Lean proof. The mathematical prose asserts the graph-to-star, layer, marking, normalization and eigenfunction identities, but they are not kernel-checked. Therefore the Lean run verifies the scalar and abstract induction core. It does not, by itself, certify the full conjecture.

`LEAN-REPORT.txt` has the clean build output and source hashes. An empty temporary directory is used for compiled modules, although the imported Mathlib build is the local pinned Mathlib checkout.

