-- Name: Han
-- Project GraphRH, Part 1 of 5: three facts about one real quadratic (plan nodes Q1, Q3, Q2).
-- Setup by Claude Code: this header, the imports, the namespace and the explanations in words.
-- Han writes every statement and proof in this file.
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Part 1: the quadratic `f(u) = 1 - l * u + q * u ^ 2`

In the whole project, `l` is an eigenvalue of the adjacency matrix and `q + 1` is the degree.
Each zero of `det(1 - u B)` (apart from `u = ±1`) is a root of this quadratic (Part 3, node B2).
This file has no graphs. It is pure algebra about real numbers and one complex number.

Paper proofs: `Docs/MathOverview.md`, section 5. Lean hints: `Docs/Plan.md`, section 3.
Work order: Q1, then Q3, then Q2 (Q2 is the longest).

Lean facts that you need here:
* You cannot name a variable `λ`, because `λ` is a keyword. Use `l` or `μ`.
* A real number `x` inside an equation in `ℂ` must be written `(x : ℂ)`.
* `push_cast` moves the casts inward (LC26 L6–L7). A `calc` chain with `ring` and `rw` steps
  proves an equation from a hypothesis (LC26 L2; Guide A3).
* All tactics in these hints are from the lectures; Guide section 0 says which lecture.
-/

namespace GraphRH

/-! ## Q1: an eigenvalue in the Ramanujan range gives a root on the critical circle

**In words.** Let `l` and `q` be real numbers with `q > 0` and `l ^ 2 ≤ 4 * q`.
Let `u` be a complex number with `1 - l * u + q * u ^ 2 = 0` (an equation in `ℂ`).
Then `Complex.normSq u = 1 / q`, that is `|u| ^ 2 = 1 / q`.

**Why it is true.** Write `u = x + i y`.
* If `y ≠ 0`: the imaginary part of the equation is `y * (2 q x - l) = 0`, so `2 q x = l`.
  Put this into the real part. The result is `q * (x ^ 2 + y ^ 2) = 1`.
* If `y = 0`: `u` is a real root. A real root exists only if `l ^ 2 ≥ 4 q`, so `l ^ 2 = 4 q`.
  Then the root is the double root `x = l / (2 q)`, and `q x ^ 2 = l ^ 2 / (4 q) = 1`.

**Lean route.** Take the real part and the imaginary part of the hypothesis
(`congrArg Complex.re`, `congrArg Complex.im`, then `simp` with `Complex.mul_re`, `Complex.mul_im`).
Then `Complex.normSq_apply`, `by_cases hy : u.im = 0`, `calc` steps with `ring`,
`field_simp` and `linarith`.
Guide examples A1, A2, A3 practise these steps.

**Your work.** Write the statement with `:= by sorry` first, then the proof. -/

-- Q1 here

lemma normSq_eq_one_div_of_root (l q : ℝ) (hq : 0 < q) (hlq : l ^ 2 ≤ 4 * q) (u : ℂ)
    (hu : 1 - l * u + q * u ^ 2 = 0) :
    Complex.normSq u = 1 / q := by sorry


/-! ## Q3: the exempt eigenvalues `l = ± (q + 1)`

**In words.** Let `q` be a real number and `ε = 1` or `ε = -1`. For every complex `u`,
`1 - ε (q + 1) u + q u ^ 2 = (1 - ε u) * (1 - ε q u)`.
So the roots are `u = ε` and `u = ε / q`. Both lie outside the open annulus `1/q < |u| < 1`.

**Why it is true.** Multiply out the right side and use `ε ^ 2 = 1`.

**Lean route.** You can state it twice (once for `ε = 1`, once for `ε = -1`); then each proof
is `ring`. Or state it with a hypothesis `ε ^ 2 = 1`
and prove it with a `calc` chain (`ring`, `rw`).

**Your work.** Statement first, then the proof. -/

-- Q3 here

lemma quadratic_factor_of_sign (q ε : ℝ) (hε : ε = 1 ∨ ε = -1) (u : ℂ) :
    1 - ε * (q + 1) * u + q * u ^ 2 = (1 - ε * u) * (1 - ε * q * u) := by sorry

/-! ## Q2: an eigenvalue outside the Ramanujan range gives a bad root

**In words.** Let `l` and `q` be real numbers with `q ≥ 2`, `4 q < l ^ 2` and `|l| < q + 1`.
Then there is a real root `u` of `1 - l u + q u ^ 2 = 0` with `1/q < |u| < 1`
and `|u| ≠ 1 / √q`.

**Why it is true.** First let `l > 0` (for `l < 0`, replace `u` by `-u`).
Let `f(u) = 1 - l u + q u ^ 2`. Then `f(1/q) > 0` and `f(1) > 0`, because `l < q + 1`.
The vertex `l / (2 q)` lies in `(1/q, 1)`, and the minimum value `1 - l ^ 2 / (4 q)` is negative.
So both roots lie in `(1/q, 1)`. The two roots are different and their product is `1/q`.
So at most one root has `|u| = 1/√q`; take the other one.

**Lean route.** Put `d = √(l ^ 2 - 4 q) > 0`. The roots are `(l - d) / (2 q)` and
`(l + d) / (2 q)`. Show `d < l - 2` and `d < 2 q - l` by a comparison of squares
(`Real.sqrt_lt'`, `Real.mul_self_sqrt`). Then the bounds follow with `div_lt_iff₀` and
`lt_div_iff₀`. It is easiest to prove the case `l > 0` as a separate lemma first.

**Your work.** Statement first. Q2 is the longest node; split it into small lemmas. -/

-- Q2 here
lemma exists_root_of_four_mul_lt_sq (l q : ℝ) (hq : 2 ≤ q) (hlq : 4 * q < l ^ 2)
    (hl : |l| < q + 1) :
    ∃ u : ℝ, 1 / q < |u| ∧ |u| < 1 ∧ |u| ≠ 1 / √q → 1 - l * u + q * u ^ 2 = 0 := by sorry


end GraphRH
