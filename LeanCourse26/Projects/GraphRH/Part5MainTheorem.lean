-- Name: Han
-- Project: the Riemann hypothesis for regular graphs (Ihara's theorem). Plan: Docs/Plan.md (G-01).
-- Part 5 of 5: the main theorem (plan nodes T1, T2, T3) and the optional example.
-- Setup by Claude Code: this header, the imports, the namespace and the explanations in words.
-- Han writes every definition, theorem and proof of the project.
import LeanCourse26.Projects.GraphRH.Part1Quadratic
import LeanCourse26.Projects.GraphRH.Part2ComplexPower
import LeanCourse26.Projects.GraphRH.Part3Bridge
import LeanCourse26.Projects.GraphRH.Part4Definitions

/-!
# The Riemann hypothesis for regular graphs

**Files of the project** (work order from `Docs/Plan.md`, section 4):

| File | Nodes | Content |
|---|---|---|
| `Part1Quadratic.lean` | Q1, Q3, Q2 | one real quadratic, no graphs |
| `Part2ComplexPower.lean` | C1, C2, C3 | `u = q ^ (-s)`, no graphs |
| `Part3Bridge.lean` | B1, B2, S1 | the TauCeti factorisation and the eigenvalue bound |
| `Part4Definitions.lean` | D1, D2, A1 | the definitions |
| this file | T1, T2, T3 | the main theorem |

Recommended order: Q1, Q3, Q2; C1–C3; B1, B2; D1, D2, A1; then T3 with T1 and T2 as `sorry`;
then T1 and T2. A later file can use a `sorry` lemma of an earlier file, so you can build
the main structure before every part is complete.

This file reads the built versions of the four part files. After you change a part,
build it again, for example: `lake build LeanCourse26.Projects.GraphRH.Part1Quadratic`.

Setup that you need here (write it yourself): the same `variable` line as in `Part3Bridge.lean`.
-/

open Finset Matrix

namespace SimpleGraph

/-! ## T1: Ramanujan if and only if the annulus form

**In words.** Let `G` be `(q + 1)`-regular with `q ≥ 2`.
Then `IsRamanujan q G ↔ SatisfiesAnnulusRH q G`.

**Why it is true** (`Docs/MathOverview.md`, section 7).
First a helper lemma: by B2, `det(1 - u B) = 0` exactly when `u ^ 2 = 1` or some quadratic
factor `1 - λ_v u + q u ^ 2` is zero (`mul_eq_zero`, `Finset.prod_eq_zero_iff`,
`eq_zero_of_pow_eq_zero`).
* (⇒) Let `u` be a zero in the annulus. `u = ±1` is not in the annulus, so `u` is a root
  of a factor. If `|λ_v| = q + 1`, Q3 gives the roots `±1` and `±1/q`: not in the annulus.
  Otherwise `λ_v ^ 2 ≤ 4 q` (Ramanujan), and Q1 gives `|u| = 1/√q`.
* (⇐) Suppose that some `λ_v` with `|λ_v| ≠ q + 1` has `|λ_v| > 2 √q`. By S1, `|λ_v| < q + 1`.
  Q2 gives a root in the annulus with `|u| ≠ 1/√q`. This contradicts the annulus form. -/

-- T1 here


/-! ## T2: the annulus form if and only if the Riemann hypothesis

**In words.** For `q ≥ 2`: `SatisfiesAnnulusRH q G ↔ SatisfiesRiemannHypothesis q G`.

**Why it is true.** Put `u = q ^ (-s)`. C2 translates the strip into the annulus and
`Re s = 1/2` into `|u| = q ^ (-1/2)`. For (⇒) start from `s` and use `u = q ^ (-s)`.
For (⇐) start from `u`; it is not zero, because it is in the annulus; C3 gives `s`. -/

-- T2 here


/-! ## T3: the main theorem `isRamanujan_iff_satisfiesRiemannHypothesis`

**In words.** Let `G` be `(q + 1)`-regular with `q ≥ 2`.
Then `IsRamanujan q G ↔ SatisfiesRiemannHypothesis q G`. No connectivity is necessary.

**Proof.** T1 and T2 (`Iff.trans`). Write this early, with T1 and T2 as `sorry`. -/

-- T3 here


/-! ## Stretch goal: the complete graph `K₄` (`q = 2`) is Ramanujan

Its eigenvalues are `3, -1, -1, -1`, and `1 ≤ 2 √2`. Do this only after T3. -/

end SimpleGraph
