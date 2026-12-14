module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-
Guide 01 for the project "the Riemann hypothesis for regular graphs" (Docs/Plan.md, G-01).
AI-written study guide (Claude Code; first version 2026-11-30, rewritten 2026-12-01
in the style of the course lectures). It contains worked examples, drills and their solutions.
It contains no Lean statement or proof of a project node.
Han writes all project code in the files `Part1Quadratic.lean` … `Part5MainTheorem.lean`.
-/

open Finset Matrix Polynomial
noncomputable section

#click_suggestions

namespace GraphRHGuide01

/-
# How to use this file

1. Read section 0 first: it lists, for each topic, where the lectures teach it.
2. Read section A from top to bottom. Put the cursor after each line and read the Infoview.
3. In section B, replace each `sorry` by your own proof.
   Compare with section E only after you tried.
4. Write the project code in the files `Part1Quadratic.lean` … `Part5MainTheorem.lean`.

Rules:
* The course permits AI explanations and hints, not an AI-written formalization of the project.
* Sections A and B use facts that are *similar to* the project nodes, *not* the nodes.
* Do not copy code from this file into the project files. Write each project line yourself.

# 0. Where the lectures teach each tool

The proofs below use only tactics from the lectures: `rw`, `exact`, `apply`, `intro`, `obtain`,
`have`, `constructor`, `use`, `left`/`right`, `by_contra`, `by_cases`, `push Not`, `calc`,
`ring`, `linarith`, `norm_num`, `positivity`, `field_simp`, `norm_cast`, `push_cast`, `simp`,
`ext`, and `exact?` / `#loogle` to find lemmas.

LC26 = LeanCourse26 (this course), LC25 = LeanCourse25 (last year, same lecture series).

| Topic | LC26 | LC25 | Examples | Prepares |
|---|---|---|---|---|
| `ring`, `rw`, `calc` | L2 | L1, L2 | A3, A6 | Q1, Q2, Q3 |
| case split: `obtain h | h`, `mul_eq_zero` | L3, L4 | L3, L4 | A14 | T1 |
| `by_contra`, `push Not`, `by_cases` | L4, L5 | L3, L4 | A4 | Q2, T1 |
| finding lemmas: `exact?`, `#loogle` | L4, L5 | L4, L5 | A7, A8 | all |
| orders: `calc` with `<`, `gcongr`, `mul_le_mul` | L4, L5 | L4, L5 | A4 | Q2, C2 |
| `rpow` (real powers) | L5 | — | A8 | C1, C2 |
| `ext` | L4, L5 | L4 | A10 | B1 |
| numbers: `norm_num`, `positivity`, `field_simp` | L6, L7 | L6 | A2, A5 | Q1, Q2, C2 |
| casts: `norm_cast`, `push_cast`, `(n : ℂ)` | L6, L7 | L6 | A15 | Q1, B2, T1 |
| `exp`, `log` | L9 | L8 | A9 | C3 |
| `Finset`, `∑`, `∏` | L10 | L10 | A14 | B2, T1 |
| ring homomorphisms, polynomials `R[X]` | L12 | L12 | A11 | B2 |
| matrices, `det`, eigenvalues | L13 | L13 | A10, A11, A12 | B1, B2, S1, D1 |
| norms `‖x‖` | — | L16 | A7 | C1, A1, T1 |
| graphs `SimpleGraph` | — | L22 | A12, A13 | D1, S1 |

The lectures do not treat real and imaginary parts (`Complex.re`, `Complex.im`) or
`Complex.normSq`. Examples A1 and A2 introduce them with the same tactics.
-/

/- # A. Worked examples -/

/- ## A1. Real and imaginary parts of a complex equation  (new; tactics from LC26 L2, L6)

An equation `z = w` in `ℂ` gives two real equations: `z.re = w.re` and `z.im = w.im`.
`congrArg Complex.re h` applies `Complex.re` to both sides of `h`.
Then `simp` computes the real part (it knows `Complex.mul_re`, `Complex.add_re`, …). -/

#check (Complex.mul_re : ∀ z w : ℂ, (z * w).re = z.re * w.re - z.im * w.im)
#check (Complex.mul_im : ∀ z w : ℂ, (z * w).im = z.re * w.im + z.im * w.re)

example (u : ℂ) (h : u * u + 1 = 0) : u.re * u.re - u.im * u.im + 1 = 0 := by
  have hre := congrArg Complex.re h
  simp at hre
  exact hre

example (u : ℂ) (h : u * u + 1 = 0) : 2 * u.re * u.im = 0 := by
  have him := congrArg Complex.im h
  simp at him
  linarith

/- ## A2. `Complex.normSq` of a concrete number  (new; `norm_num` from LC26 L6)

`Complex.normSq z` is `|z| ^ 2 = z.re * z.re + z.im * z.im`. -/

#check (Complex.normSq_apply : ∀ z : ℂ, Complex.normSq z = z.re * z.re + z.im * z.im)

example : Complex.normSq (1 + Complex.I) = 2 := by
  rw [Complex.normSq_apply]
  norm_num

/- ## A3. An equation from a hypothesis, with `calc`  (LC26 L2: `calc`, `rw`, `ring`)

Write the computation as a chain. Each step is `ring` or a rewrite with a hypothesis. -/

example (x d : ℝ) (hd : d * d = x ^ 2 - 8) : (x + d) * (x - d) = 8 := by
  calc
    (x + d) * (x - d) = x ^ 2 - d * d := by ring
    _ = x ^ 2 - (x ^ 2 - 8) := by rw [hd]
    _ = 8 := by ring

/- ## A4. A bound from a bound on the square
(LC26 L4–L5: `by_contra`, `push Not`, `mul_le_mul`)

Proof by contradiction: if `3 ≤ d`, then `3 * 3 ≤ d * d`. -/

#check (mul_le_mul : ∀ {a b c d : ℝ}, a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d)

example (d : ℝ) (hd : 0 ≤ d) (h2 : d * d < 9) : d < 3 := by
  by_contra h
  push Not at h
  have h3 : 3 * 3 ≤ d * d := mul_le_mul h h (by norm_num) hd
  linarith

/- ## A5. Square roots  (LC26 L6: numbers, `norm_num`) -/

#check (Real.mul_self_sqrt : ∀ {a : ℝ}, 0 ≤ a → √a * √a = a)
#check (Real.sqrt_pos : ∀ {x : ℝ}, 0 < √x ↔ 0 < x)

example : Real.sqrt 5 * Real.sqrt 5 = 5 := by
  apply Real.mul_self_sqrt
  norm_num

example : 0 < Real.sqrt 5 := by
  rw [Real.sqrt_pos]
  norm_num

example (q : ℝ) (hq : 0 < q) : 0 < 2 * Real.sqrt q := by
  have h : 0 < Real.sqrt q := by
    rw [Real.sqrt_pos]
    exact hq
  linarith

/- ## A6. Factorising a quadratic  (LC26 L2: `ring`) -/

example (u : ℝ) : 1 - 5 * u + 6 * u ^ 2 = (1 - 2 * u) * (1 - 3 * u) := by
  ring

/- ## A7. The norm of a complex power with a positive real base
(LC25 L16: norms; LC26 L4–L5: finding the lemma with `exact?`) -/

#check (Complex.norm_cpow_eq_rpow_re_of_pos :
  ∀ {x : ℝ}, 0 < x → ∀ y : ℂ, ‖(x : ℂ) ^ y‖ = x ^ y.re)

example (s : ℂ) : ‖((3 : ℝ) : ℂ) ^ s‖ = (3 : ℝ) ^ s.re := by
  apply Complex.norm_cpow_eq_rpow_re_of_pos -- found with `exact?`
  norm_num

/- ## A8. Real powers with base > 1 are strictly increasing  (LC26 L5: `rpow`) -/

#check (Real.rpow_lt_rpow_left_iff : ∀ {x y z : ℝ}, 1 < x → (x ^ y < x ^ z ↔ y < z))

example (t : ℝ) : (2 : ℝ) ^ t < (2 : ℝ) ^ (3 : ℝ) ↔ t < 3 := by
  apply Real.rpow_lt_rpow_left_iff
  norm_num

/- ## A9. `exp` undoes `log` away from `0`  (LC26 L9; LC25 L8) -/

#check (Complex.exp_log : ∀ {x : ℂ}, x ≠ 0 → Complex.exp (Complex.log x) = x)

example : Complex.exp (Complex.log 7) = 7 := by
  apply Complex.exp_log
  norm_num

/- ## A10. Two matrices are equal if all entries are equal
(LC26 L13: matrices; LC26 L4–L5: `ext`; LC26 L4: `by_cases`) -/

example : (1 : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) = 1 := by
  ext i j
  rw [Matrix.map_apply]
  by_cases h : i = j
  · rw [h]
    simp
  · simp [h]

/- ## A11. A ring homomorphism commutes with the determinant
(LC26 L12: ring homomorphisms and polynomials; LC26 L13: `det`)

Evaluation of a polynomial at `a` is the ring homomorphism `Polynomial.evalRingHom a`. -/

#check (RingHom.map_det :
  ∀ (f : ℝ[X] →+* ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ[X]), f M.det = (f.mapMatrix M).det)

example (M : Matrix (Fin 2) (Fin 2) ℝ[X]) :
    Polynomial.evalRingHom (2 : ℝ) M.det =
      ((Polynomial.evalRingHom (2 : ℝ)).mapMatrix M).det := by
  exact RingHom.map_det _ _

/- ## A12. Graphs, regularity and real eigenvalues  (LC25 L22: graphs; LC26 L13: eigenvalues)

The adjacency matrix of a simple graph is symmetric, so it is Hermitian over `ℝ`.
Its eigenvalues are real numbers, indexed by the vertices. -/

#check ((⊤ : SimpleGraph (Fin 4)).isHermitian_adjMatrix ℝ).eigenvalues

/-- The complete graph on 4 vertices is 3-regular: every vertex has 3 neighbours. -/
example : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  exact SimpleGraph.IsRegularOfDegree.top

#check @Matrix.IsHermitian.eigenvalues
#check @SimpleGraph.isHermitian_adjMatrix

/- ## A13. A tour of TauCeti's Ihara API (read the types in the Infoview) -/

#check @SimpleGraph.hashimotoMatrix
#check @SimpleGraph.iharaZeta
#check @SimpleGraph.iharaZeta_mul_charpolyRev
#check @SimpleGraph.charpolyRev_hashimotoMatrix_of_isRegularOfDegree
#check @Matrix.charpolyRev

/- ## A14. A product is zero if and only if a factor is zero
(LC26 L3–L4: `mul_eq_zero`, `obtain h | h`; LC26 L10: `Finset` and `∏`) -/

#check (mul_eq_zero : ∀ {a b : ℝ}, a * b = 0 ↔ a = 0 ∨ b = 0)
#check (Finset.prod_eq_zero_iff :
  ∀ {s : Finset ℕ} {f : ℕ → ℝ}, ∏ i ∈ s, f i = 0 ↔ ∃ i ∈ s, f i = 0)

example (a : ℝ) (h : (a - 1) * (a - 2) = 0) : a = 1 ∨ a = 2 := by
  rw [mul_eq_zero] at h
  obtain h1 | h2 := h
  · left
    linarith
  · right
    linarith

example (a : ℝ) (h : ∏ i ∈ range 3, (a - i) = 0) : ∃ i ∈ range 3, a = i := by
  rw [Finset.prod_eq_zero_iff] at h
  obtain ⟨i, hi, hai⟩ := h
  use i
  constructor
  · exact hi
  · linarith

/- ## A15. Casts between `ℕ`, `ℝ` and `ℂ`  (LC26 L6–L7: `norm_cast`, `push_cast`)

`push_cast` moves the arrows `↑` inward; `norm_cast` moves them outward. -/

example (a b : ℝ) : ((a * b + 1 : ℝ) : ℂ) = (a : ℂ) * (b : ℂ) + 1 := by
  push_cast
  ring

example (q : ℕ) (h : (q : ℝ) = 2) : q = 2 := by
  norm_cast at h

/- # B. Drills (not project nodes). Replace each `sorry`. -/

/-- B1: the real part of a complex equation (like A1). -/
example (u : ℂ) (h : 2 * u = 4) : u.re = 2 := by
  sorry

/-- B2: a `normSq` computation (like A2). -/
example : Complex.normSq (2 - Complex.I) = 5 := by
  sorry

/-- B3: a `calc` proof (like A3). -/
example (x d : ℝ) (hd : d * d = x ^ 2 - 12) : (x - d) * (x + d) = 12 := by
  sorry

/-- B4: a bound from a bound on the square (like A4). -/
example (d : ℝ) (hd : 0 ≤ d) (h2 : d * d < 16) : d < 4 := by
  sorry

/-- B5: factorise (like A6). -/
example (u : ℝ) : 1 + 7 * u + 12 * u ^ 2 = (1 + 3 * u) * (1 + 4 * u) := by
  sorry

/-- B6: the norm of a complex power (like A7). -/
example (s : ℂ) : ‖((5 : ℝ) : ℂ) ^ s‖ = (5 : ℝ) ^ s.re := by
  sorry

/-- B7: a case split on a product (like A14). -/
example (u : ℝ) (h : (1 - u) * (1 - 3 * u) = 0) : u = 1 ∨ u = 1 / 3 := by
  sorry

/-
# C. The project nodes in words

See `Docs/Plan.md`, section 3, and the explanations in the files `Part1Quadratic.lean` …
`Part5MainTheorem.lean`.

# D. Words and symbols

| Word | Meaning | Lean |
|---|---|---|
| Hashimoto matrix B | non-backtracking matrix on darts | `G.hashimotoMatrix R` |
| `charpolyRev` | det(1 − X·M), the reversed characteristic polynomial | `Matrix.charpolyRev` |
| Ihara zeta | ζ(u) = exp(∑ N_m u^m / m) = det(1 − uB)⁻¹ | `G.iharaZeta` |
| (q+1)-regular | every vertex has degree q + 1 | `G.IsRegularOfDegree (q + 1)` |
| adjacency eigenvalues | the real eigenvalues λ_v of the adjacency matrix | `eigenvalues v` |
| complex power | q^(−s) for real q > 0 | `(q : ℂ) ^ (-s)` |
| real power | q^t for real t | `(q : ℝ) ^ t` (`Real.rpow`) |
| normSq | ‖z‖² = re² + im² | `Complex.normSq` |
-/

/- # E. Solutions of the drills -/

example (u : ℂ) (h : 2 * u = 4) : u.re = 2 := by
  have hre := congrArg Complex.re h
  simp at hre
  linarith

example : Complex.normSq (2 - Complex.I) = 5 := by
  rw [Complex.normSq_apply]
  norm_num

example (x d : ℝ) (hd : d * d = x ^ 2 - 12) : (x - d) * (x + d) = 12 := by
  calc
    (x - d) * (x + d) = x ^ 2 - d * d := by ring
    _ = x ^ 2 - (x ^ 2 - 12) := by rw [hd]
    _ = 12 := by ring

example (d : ℝ) (hd : 0 ≤ d) (h2 : d * d < 16) : d < 4 := by
  by_contra h
  push Not at h
  have h4 : 4 * 4 ≤ d * d := mul_le_mul h h (by norm_num) hd
  linarith

example (u : ℝ) : 1 + 7 * u + 12 * u ^ 2 = (1 + 3 * u) * (1 + 4 * u) := by
  ring

example (s : ℂ) : ‖((5 : ℝ) : ℂ) ^ s‖ = (5 : ℝ) ^ s.re := by
  apply Complex.norm_cpow_eq_rpow_re_of_pos
  norm_num

example (u : ℝ) (h : (1 - u) * (1 - 3 * u) = 0) : u = 1 ∨ u = 1 / 3 := by
  rw [mul_eq_zero] at h
  obtain h1 | h2 := h
  · left
    linarith
  · right
    linarith

end GraphRHGuide01
