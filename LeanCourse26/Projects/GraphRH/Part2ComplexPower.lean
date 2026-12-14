-- Name: Han
-- Project GraphRH, Part 2 of 5: the change of variables u = q ^ (-s) (plan nodes C1, C2, C3).
-- Setup by Claude Code: this header, the imports, the namespace and the explanations in words.
-- Han writes every statement and proof in this file.
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Part 2: complex powers of a real number `q > 1`

The Riemann hypothesis speaks about `s` with `0 < Re s < 1`. The factorisation speaks about
`u = q ^ (-s)`. This file translates between the two pictures:

| `s` (strip) | `u = q ^ (-s)` (annulus) |
|---|---|
| `0 < Re s < 1` | `1/q < |u| < 1` |
| `Re s = 1/2` | `|u| = q ^ (-1/2)` |

Paper proofs: `Docs/MathOverview.md`, section 6. This file has no graphs.

Lean facts that you need here:
* The complex power is `(q : ℂ) ^ (-s)`; the real power is `(q : ℝ) ^ (t : ℝ)` (`Real.rpow`).
* `‖z‖` is the absolute value of a complex number `z`.
-/

namespace GraphRH

/-! ## C1: the absolute value of a complex power

**In words.** Let `q` be a real number with `q > 0` and `s` a complex number.
Then `‖(q : ℂ) ^ (-s)‖ = q ^ (-(Re s))`.

**Why it is true.** `q ^ (-s) = exp(-s log q)`, and `|exp z| = exp(Re z)`.

**Lean route.** Mathlib has it almost directly: `Complex.norm_cpow_eq_rpow_re_of_pos`.
Then `Complex.neg_re`. -/

-- C1 here
lemma norm_ofReal_cpow_neg (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by sorry

/-! ## C2: the strip corresponds to the annulus

**In words.** Let `q > 1` be real and `s` complex. Then
(a) `0 < Re s < 1` if and only if `1/q < ‖(q : ℂ) ^ (-s)‖ < 1`, and
(b) `Re s = 1/2` if and only if `‖(q : ℂ) ^ (-s)‖ = q ^ (-1/2)`.
You can make (a) and (b) two separate lemmas.

**Why it is true.** By C1 the absolute value is `q ^ (-(Re s))`.
The function `t ↦ q ^ (-t)` is strictly decreasing for `q > 1`. It has the value
`1` at `t = 0`, `1/q` at `t = 1` and `q ^ (-1/2)` at `t = 1/2`.

**Lean route.** C1, then `Real.rpow_lt_rpow_left_iff` (strict monotonicity in the exponent),
`Real.rpow_neg_one`, `Real.rpow_zero`. For (b), use injectivity of `t ↦ q ^ t`
or two inequalities. -/

-- C2 here

lemma strip_iff_annulus (q : ℝ) (hq : 1 < q) (s : ℂ) :
    0 < s.re ∧ s.re < 1 ↔ 1 / q < ‖(q : ℂ) ^ (-s)‖ ∧ ‖(q : ℂ) ^ (-s)‖ < 1 := by sorry

lemma re_eq_half_iff_norm_cpow (q : ℝ) (hq : 1 < q) (s : ℂ) :
    s.re = 1 / 2 ↔ ‖(q : ℂ) ^ (-s)‖ = 1 / 2 := by sorry


/-! ## C3: every nonzero `u` is a power `q ^ (-s)`

**In words.** Let `q > 1` be real and `u ≠ 0` complex. Then there is a complex `s`
with `u = (q : ℂ) ^ (-s)`. (One choice: `s = - log u / log q`.)

**Why it is true.** `q ^ (-s) = exp(-s log q) = exp(log u) = u`.

**Lean route.** `Complex.cpow_def` (or `Complex.cpow_def_of_ne_zero`), `Complex.exp_log`,
`field_simp`. You need `Complex.log q ≠ 0`; it follows from `q > 1`
(`Complex.ofReal_log`, `Real.log_pos`). -/

-- C3 here

lemma exists_cpow_neg_eq (q : ℝ) (hq : 1 < q) (u : ℂ) (hu : u ≠ 0) :
    ∃ s : ℂ, u = (q : ℂ) ^ (-s) := by sorry



end GraphRH
