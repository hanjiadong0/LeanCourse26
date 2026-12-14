-- Guide 06: The frame-normalisation engine (nodes E1-E14 of EngineBlueprint.md)
-- AI-written study guide (Claude Code, 2026-11-26). It contains AI-written worked examples,
-- drills and their solutions. It contains no Lean statement or proof of a project node.
-- Han writes all project code in the project files (`Projects/Iwasawa/Engine.lean` and
-- `Projects/Iwasawa/Engine/*.lean`).
import Mathlib

open Matrix
open scoped ComplexOrder

namespace Guide06

/-!
# Guide 06: The frame-normalisation engine

## How to use this file

1. Read Part D (words and symbols) first. Keep it open while you write.
2. Read Part A from top to bottom. Put the cursor after each line and read the Infoview.
3. In Part B, replace each `sorry` by your own proof. Compare with Part E only after you tried.
4. Read Part C one node at a time, when you start that node.
5. Write the project code in your project files, not in this file.

## What you can do after this guide

- Write and read the types of the engine: frames `Matrix n k 𝕜`, the Gram matrix `Xᴴ * X`,
  allowed changes `b : GL k 𝕜` with `BlockTriangular`, unitary matrices.
- Define your own predicates with `def … : Prop` and unfold them.
- Use the Mathlib LDL decomposition and know which instances it needs.
- Use the closure lemmas of block triangular matrices.
- Move between `b : GL k 𝕜` and its matrix `(b : Matrix k k 𝕜)`.

## Rules for this file

- The LeanCourse26 syllabus (page 2, Generative AI Policy) permits AI explanations of Lean
  concepts and tactics, and hints. It does not permit an AI-written complete proof of project work.
- Part A and Part B use facts that are similar to the project nodes but different from them.
- Part C contains the mathematics and hints of the nodes, with Mathlib names, but no Lean
  statement or proof.
- Do not copy code from this file into a project file. For a project node, write each line yourself.
- A successful Lean check does not show that you understand a proof.

## Two lines that every engine file needs

    open Matrix
    open scoped ComplexOrder

The second line gives 𝕜 its order (ℝ and ℂ, and every `RCLike 𝕜`). Without it, Lean reports
"failed to synthesize instance PartialOrder 𝕜" as soon as you write `S.PosDef`.
Mathlib's own LDL file uses the same line.

## Update 2026-11-30: the first project is plan L-03 (`LDLPlan.md`)

The first project is now the Cholesky route of `LDLPlan.md`. Its node names (A1, A2, C1-C7,
T1, T2) are different from the example numbers A1-A14 of Part A below. This table shows which
worked examples prepare which L-03 node:

| L-03 node                          | Worked examples in Part A               |
|------------------------------------|-----------------------------------------|
| A1  Lᴴ of lower is upper           | A1 (conjugate transpose), A4 (triangular) |
| A2  same Gram matrix, orthonormal  | A1, A2 (Gram matrix), A8 (inverses)     |
| C1-C2  D positive definite         | A6 (PosDef), A7 (LDL and its instances) |
| C3-C5  δ = √D                      | A5 (diagonal), A10 (square roots in 𝕜)  |
| C6-C7  Cholesky factor R           | A4, A7, A13 (the numerical run: R = b⁻¹) |
| T1, T2  Gram-Schmidt, G = K·B      | A9 (unitary), A13                       |

Part C (nodes E1-E14) is now a later extension. For L-03, read `LDLPlan.md`, section 2.
-/

/-! # Part A: worked examples -/

section PartA

/-! ### A1. The conjugate transpose

`Xᴴ` (type `\^H`) swaps rows and columns and conjugates the entries. Over ℝ, conjugation does
nothing, so `Aᴴ = Aᵀ`. Mathlib has this fact as `Matrix.conjTranspose_eq_transpose_of_trivial`.
Here is a direct proof: `ext i j` reduces an equation of matrices to an equation of entries. -/

example (A : Matrix (Fin 2) (Fin 2) ℝ) : Aᴴ = Aᵀ := by
  ext i j
  simp [conjTranspose_apply]

example (A : Matrix (Fin 2) (Fin 2) ℝ) : Aᴴ = Aᵀ :=
  conjTranspose_eq_transpose_of_trivial A

/-! ### A2. Shapes: a frame and its Gram matrix

A frame with 3 rows and 2 columns is a `Matrix (Fin 3) (Fin 2) ℝ`. Its conjugate transpose has
2 rows and 3 columns, so the Gram matrix `Aᴴ * A` is 2 × 2. Lean checks the shapes for you:
the line below compiles only because the shapes fit. -/

example (A : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Aᴴ * A

/-! The rule for the conjugate transpose of a product swaps the order: -/

example {A B : Matrix (Fin 2) (Fin 2) ℂ} : (A * B)ᴴ = Bᴴ * Aᴴ := conjTranspose_mul A B

/-! ### A3. A predicate of your own (`def … : Prop`)

A predicate is a definition whose value is a statement. This one says "X is symmetric".
It is not one of your nodes; your nodes E1-E3 have the same form.
`unfold` replaces the name by its definition in the goal. -/

def IsSymmetricSquare {n : Type*} (X : Matrix n n ℝ) : Prop := Xᵀ = X

example : IsSymmetricSquare (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold IsSymmetricSquare
  simp

/-! ### A4. Block triangular matrices

`M.BlockTriangular wt` means: if `wt j < wt i` then `M i j = 0`. So entries below the
"level staircase" are zero. With `wt = id` on `Fin 2`, it means upper triangular.
`intro i j h` takes the two indices and the hypothesis `h : j < i`; `fin_cases` checks all
index pairs. -/

example : (!![(1 : ℝ), 2; 0, 3]).BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-! The closure lemmas take the hypotheses as arguments, with dot notation:
`hM.mul hN` is `Matrix.BlockTriangular.mul hM hN`. It needs a `LinearOrder` on the levels. -/

example {M N P : Matrix (Fin 3) (Fin 3) ℝ} (wt : Fin 3 → ℕ)
    (hM : M.BlockTriangular wt) (hN : N.BlockTriangular wt) (hP : P.BlockTriangular wt) :
    (M * N * P).BlockTriangular wt :=
  (hM.mul hN).mul hP

/-! ### A5. Diagonal matrices

`diagonal d` is the diagonal matrix with entries `d i`. Products of diagonal matrices multiply
the entries (`diagonal_mul_diagonal`). `![a, b]` is the function `Fin 2 → ℝ` with values a, b. -/

example : diagonal ![(2 : ℝ), 3] * diagonal ![5, 7] = diagonal ![10, 21] := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-! ### A6. Positive definite matrices

`S.PosDef` needs the order on the entries (see the two lines at the top). Over a general
`RCLike 𝕜` the same works. A hypothesis `hS : S.PosDef` carries more facts; dot notation
extracts them, for example `hS.isHermitian`. -/

example : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := Matrix.PosDef.one

example {𝕜 : Type*} [RCLike 𝕜] {S : Matrix (Fin 3) (Fin 3) 𝕜} (hS : S.PosDef) :
    S.IsHermitian :=
  hS.isHermitian

/-! ### A7. The LDL decomposition and its instances

`LDL.lower hS` and `LDL.diag hS` are matrices built from `hS : S.PosDef`. The main equation is
`LDL.lower_conj_diag`. The index type must have `LinearOrder`, `WellFoundedLT` and
`LocallyFiniteOrderBot`. `Fin m` has all three, so start with `Fin m` as column type. -/

example {𝕜 : Type*} [RCLike 𝕜] {S : Matrix (Fin 3) (Fin 3) 𝕜} (hS : S.PosDef) :
    LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᴴ = S :=
  LDL.lower_conj_diag hS

example {m : ℕ} : LinearOrder (Fin m) := inferInstance
example {m : ℕ} : WellFoundedLT (Fin m) := inferInstance
example {m : ℕ} : LocallyFiniteOrderBot (Fin m) := inferInstance

/-! ### A8. Invertible matrices as `GL`

`b : GL (Fin 2) ℝ` is an invertible matrix packed with its inverse. Write
`(b : Matrix (Fin 2) (Fin 2) ℝ)` to use it as a matrix (Lean shows `↑b`).
`simp` knows that `↑b * ↑b⁻¹ = 1`. -/

example (b : GL (Fin 2) ℝ) :
    (b : Matrix (Fin 2) (Fin 2) ℝ) * ((b⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp

/-! ### A9. Unitary matrices

`unitaryGroup n 𝕜` is a submonoid; membership is `A ∈ unitaryGroup n 𝕜`.
`mem_unitaryGroup_iff'` turns it into `star A * A = 1`. For matrices, `star A` is `Aᴴ`. -/

example : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := one_mem _

example {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A ∈ unitaryGroup (Fin 2) ℂ) : star A * A = 1 := by
  rw [mem_unitaryGroup_iff'] at h
  exact h

/-! ### A10. Square roots and real numbers inside 𝕜

`Real.sqrt x` (written `√x`) and `Real.mul_self_sqrt : 0 ≤ x → √x * √x = x`.
A real number becomes an element of 𝕜 by the coercion `(x : 𝕜)`, which is `RCLike.ofReal x`. -/

example : Real.sqrt 4 * Real.sqrt 4 = 4 := Real.mul_self_sqrt (by norm_num)

example (x : ℝ) : (x : ℂ) = RCLike.ofReal x := rfl

/-! ### A11. The lexicographic order (for node E5)

`toLex (a, b)` compares first `a`, then `b`. So (1, 5) comes before (2, 0). -/

example : toLex ((1 : ℕ), (5 : ℕ)) < toLex ((2 : ℕ), (0 : ℕ)) := by decide

/-! ### A12. Determinants of triangular matrices

For a 2 × 2 matrix, `det_fin_two_of` gives the formula. For triangular matrices in general,
`Matrix.det_of_upperTriangular` says: the determinant is the product of the diagonal. -/

example : (!![(2 : ℝ), 5; 0, 3]).det = 6 := by
  rw [det_fin_two_of]
  norm_num

/-! ### A13. The whole route on one numerical example (a calculation, not node E8)

g = ((3, 1), (4, 2)).
1. Gram matrix S = gᵀ·g = ((25, 11), (11, 5)).
2. LDL by hand: L = ((1, 0), (11/25, 1)), D = diag(25, 4/25); check L·D·Lᵀ = S.
3. b = (Lᵀ)⁻¹·D^(−1/2) = ((1, −11/25), (0, 1))·diag(1/5, 5/2) = ((1/5, −11/10), (0, 5/2)).
4. g·b = ((3/5, −4/5), (4/5, 3/5)): orthonormal columns, and b is upper triangular.
Lean checks steps 1, 2 and 4 by computation. `ext i j` and `fin_cases` reduce to entries. -/

example : (!![(3 : ℝ), 1; 4, 2])ᵀ * !![(3 : ℝ), 1; 4, 2] = !![(25 : ℝ), 11; 11, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

example : !![(1 : ℝ), 0; 11/25, 1] * !![(25 : ℝ), 0; 0, 4/25] * (!![(1 : ℝ), 0; 11/25, 1])ᵀ
    = !![(25 : ℝ), 11; 11, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

example : !![(3 : ℝ), 1; 4, 2] * !![(1 : ℝ)/5, -11/10; 0, 5/2] = !![(3 : ℝ)/5, -4/5; 4/5, 3/5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

example : (!![(3 : ℝ)/5, -4/5; 4/5, 3/5])ᵀ * !![(3 : ℝ)/5, -4/5; 4/5, 3/5] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ### A14. The prime 5 on one numerical example (a calculation, not nodes E12-E13)

g = ((1/5, 1), (1, 0)) over ℚ. Column 1 times 5 gives (1, 5); column 2 becomes
((1, 0) − (1, 5))/5 = (0, −1). So b = ((5, −1), (0, 1/5)), upper triangular, and
g·b = ((1, 0), (5, −1)) has integer entries and determinant −1, a unit at 5. -/

example : !![(1 : ℚ)/5, 1; 1, 0] * !![(5 : ℚ), -1; 0, 1/5] = !![(1 : ℚ), 0; 5, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

example : (!![(1 : ℚ), 0; 5, -1]).det = -1 := by
  rw [det_fin_two_of]
  norm_num

end PartA

/-! # Part B: drills (not project nodes). Replace each `sorry`. -/

section PartB

/-- B1. A lower triangular matrix is block triangular for the reversed order of the levels. -/
example : (!![(1 : ℝ), 0; 4, 3]).BlockTriangular (fun i : Fin 2 => (1 : ℕ) - i) := by
  sorry

/-- B2. The conjugate transpose of a product of three matrices. -/
example {A B C : Matrix (Fin 2) (Fin 2) ℂ} : (A * B * C)ᴴ = Cᴴ * Bᴴ * Aᴴ := by
  sorry

/-- B3. Prove this equation. Then, as extra practice, write a predicate `IsIdempotent`
(X * X = X) in the style of A3 and state "the identity is idempotent" with it.
Part E shows one way. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = 1 := by
  sorry

/-- B4. Use `b⁻¹` and `b` as matrices, in the other order than in A8. -/
example (b : GL (Fin 3) ℝ) :
    ((b⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * (b : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  sorry

/-- B5. A square root. -/
example : Real.sqrt 9 * Real.sqrt 9 = 9 := by
  sorry

/-- B6. The product of two unitary matrices is unitary (hint: `mul_mem`). -/
example {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) : A * B ∈ unitaryGroup (Fin 2) ℂ := by
  sorry

end PartB

/-!
# Part C: the nodes, in words (no Lean statements)

Files: `Projects/Iwasawa/Engine/*.lean`; root file `Projects/Iwasawa/Engine.lean`.
Each file starts with `import Mathlib`, `open Matrix` and `open scoped ComplexOrder`
(later files also import the earlier ones, for example `import LeanCourse26.Projects.Iwasawa.Engine.Basic`).
Imports between project files work (tested on 2026-11-26). VS Code builds the imported file
automatically. After you change `Basic.lean`, click "Restart File" in a file that imports it.
On the command line: `lake build LeanCourse26.Projects.Iwasawa.Engine.Basic`.

### E1-E3 (`Engine/Basic.lean`): the vocabulary
- E1 `IsFrame X`: the map v ↦ X·v is injective. Mathlib: `Function.Injective X.mulVec`.
- E2 `IsAllowed b wt`: the matrix of `b : GL k 𝕜` is block triangular for `wt`.
- E3 `IsOrthonormalFrame X`: `Xᴴ * X = 1` (a k × k equation).
- Form: like A3. Decide the arguments: which types (`𝕜`, `n`, `k`, the level type) and which
  instances (`[RCLike 𝕜]`, `[Fintype n]`, `[Fintype k]`, `[DecidableEq k]`, `[LinearOrder α]`).
- Check each definition with an `example` like A3: the identity frame (n = k) is orthonormal.

### E4 (`Engine/OneColumn.lean`): one column
- Math: X ≠ 0 with one column; c = 1/√(Xᴴ X) makes the column a unit vector.
- Hint: the 1 × 1 matrix `Xᴴ * X` has one entry, a real number ≥ 0 (as an element of 𝕜).
  First prove a fact about that entry, then build `b` from a nonzero scalar.
- Tools: A2, A8, A10. This node is practice; later nodes do not need it.

### E5 (`Engine/Levels.lean`): from triangular to block triangular
- Math: if `b` is upper triangular for an order of the columns that respects the levels
  (wt i < wt j implies i before j), then `b` is block triangular for `wt`.
- Hint: unfold `BlockTriangular` (see A4: it is a statement about all `i j` with `wt j < wt i`).
  The lexicographic order of A11 respects the levels.
- Do it after E8; for `Fin m` with `wt = id` you do not need it.

### E6 (`Engine/RCLike.lean`): the Gram matrix is positive definite
- Math: for a frame X, vᴴ(XᴴX)v = |Xv|² > 0 when v ≠ 0.
- Mathlib: `Matrix.PosDef.conjTranspose_mul_self` takes the matrix and a proof of
  `Function.Injective A.mulVec`. Read its full type with `#check` first.

### E7 (`Engine/RCLike.lean`): LDL for the Gram matrix
- Math: S = L·D·Lᴴ with L lower unitriangular and D diagonal with positive entries.
- Mathlib: A7 (`LDL.lower`, `LDL.diag`, `LDL.lower_conj_diag`, `LDL.lowerInv`,
  `LDL.isLowerTriangular_lowerInv`, `LDL.diag_eq_lowerInv_conj`).
- Hint: positivity of the diagonal comes from `LDL.diag_eq_lowerInv_conj` and positive
  definiteness of S (apply the definition of `PosDef` to a standard basis vector).

### E8 (`Engine/RCLike.lean`): the ℝ/ℂ theorem for `Fin m` columns
- Math: b = (Lᴴ)⁻¹·D^(−1/2) is upper triangular and (Xb)ᴴ(Xb) = bᴴ S b = 1.
- Plan: (1) build D^(−1/2) as a `diagonal` with entries `(√d_i)⁻¹` (A5, A10);
  (2) show `bᴴ * S * b = 1` by rewriting with `conjTranspose_mul`, `Matrix.mul_assoc`,
  `LDL.lower_conj_diag`, and the inverse lemmas; (3) show triangularity with
  `blockTriangular_inv_of_blockTriangular` and the closure lemmas (A4);
  (4) package `b` as an element of `GL` (its determinant is a unit).
- Hint: write the matrix identity on paper first, with every bracket.

### E9 (`Engine/Square.lean`): G = K·B
- Math: for a square frame g, X·b orthonormal means g·b is unitary, so g = (g·b)·b⁻¹.
- Tools: A8, A9.

### E10 (`Engine/Square.lean`): uniqueness
- Math: unitary and upper triangular with positive diagonal implies the identity.
  Blueprint A-02, nodes U1-U3, give the plan.

### E11 (`Engine/Square.lean`): determinant and Goldfeld Prop. 1.2.6
- Math: |det g| is the product of the diagonal of the triangular factor (A12).
  Goldfeld's form g = z·k·d over ℝ follows (blueprint A-02, F1-F4, THM).

### E12-E14 (stretch): valuation rings and the product rule
- E12-E13 (`Engine/ValuationRing.lean`): `ValuationRing.cond` gives, for any a and b,
  some c with a·c = b or b·c = a. Pivot = the entry that divides all others in its column.
  Worked example on paper: at the prime 5, ((1/5, 1), (1, 0)) · ((5, −1), (0, 1/5)) =
  ((1, 0), (5, −1)).
- E14 (`Engine/Product.lean`): componentwise.

### The order of work
E1-E3 → E4 → E6 → E7 → E8 → E9 → E10 → E11 → E5 → (E12-E14).
-/

/-!
# Part D: words and symbols

| Symbol | How to type | Meaning |
|---|---|---|
| `ᴴ` | `\^H` | conjugate transpose |
| `ᵀ` | `\^T` | transpose |
| `⁻¹` | `\inv` | inverse |
| `↑b` | (Lean shows it) | `b : GL k 𝕜` used as a matrix |
| `𝕜` | `\bbk` | the field (ℝ or ℂ) |
| `√x` | `\sqrt` | `Real.sqrt x` |
| `![a, b]` | | a function `Fin 2 → R` |
| `!![a, b; c, d]` | | a 2 × 2 matrix |

| Type | Meaning |
|---|---|
| `Matrix n k 𝕜` | n × k matrices (rows indexed by `n`, columns by `k`) |
| `GL k 𝕜` | invertible k × k matrices |
| `unitaryGroup n 𝕜` | unitary n × n matrices (a submonoid) |
| `Fin m` | the index set {0, …, m − 1} |

| Instance | Why |
|---|---|
| `[RCLike 𝕜]` | 𝕜 is ℝ or ℂ |
| `[Fintype n]` | matrix multiplication sums over `n` |
| `[DecidableEq k]` | needed for `1 : Matrix k k 𝕜` and `GL k 𝕜` |
| `[LinearOrder α]` | levels can be compared (`BlockTriangular.mul` needs it) |
| `open scoped ComplexOrder` | the order on 𝕜, for `PosDef` |

Names that do NOT exist in this Mathlib: `Matrix.HasLeftInv`, `Matrix.nonsing_inv`,
`Matrix.posDef_conjTranspose_mul_self_iff`, `ValuationRing.cond'`, and `gramSchmidt` without
the namespace `InnerProductSpace`.
-/

/-! # Part E: solutions of the drills -/

section PartE

example : (!![(1 : ℝ), 0; 4, 3]).BlockTriangular (fun i : Fin 2 => (1 : ℕ) - i) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

example {A B C : Matrix (Fin 2) (Fin 2) ℂ} : (A * B * C)ᴴ = Cᴴ * Bᴴ * Aᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]

def IsIdempotent {n : Type*} [Fintype n] (X : Matrix n n ℝ) : Prop := X * X = X

example : IsIdempotent (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold IsIdempotent
  simp

example (b : GL (Fin 3) ℝ) :
    ((b⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * (b : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  simp

example : Real.sqrt 9 * Real.sqrt 9 = 9 := Real.mul_self_sqrt (by norm_num)

example {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) : A * B ∈ unitaryGroup (Fin 2) ℂ :=
  mul_mem hA hB

end PartE

end Guide06
