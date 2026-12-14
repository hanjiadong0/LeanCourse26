# Engine blueprint: vocabulary, names and file structure

> **2026-11-30: this is now a later extension.** The first project is `LDLPlan.md` (plan L-03: 13 Mathlib-style nodes in layers A, C and T; graph McCabe complexity 8; T1 there is E6–E8 here).

> **Status: AI draft E-01.** Claude Code wrote this file on 2026-11-26 at Han's request, while Han was away.
> Han owns it. It contains mathematics, suggested names, file structure, Mathlib pointers and hints, but **no Lean statements, definitions or proofs of project nodes** (course AI policy). Han writes all Lean code.
> Every Mathlib name below was checked with `#check` in this course's Mathlib (commit c55e6e7) on 2026-11-26. Five candidate names do **not** exist there; they are listed in section 6.

## 1. The goal in one sentence

For a frame X (an n × k matrix whose columns are linearly independent) and a level function `wt` on its columns, find an invertible k × k matrix b, block upper triangular for `wt`, such that X·b is nice: orthonormal over ℝ or ℂ, primitive over a valuation ring. Square X gives the Iwasawa decomposition (Goldfeld, Prop. 1.2.6), which stays the core of the course project.

## 2. Design decision: one interface, the best proof for each case

The earlier idea "one induction engine for all cases" is refined here, because the two cases have different natural proofs:

| Case | Natural proof | Why |
|---|---|---|
| ℝ or ℂ | **directly**, with Mathlib's LDL decomposition of the Gram matrix Xᴴ·X | LDL already does the column-by-column work; no induction needed |
| valuation ring | **induction on the columns**, pivot of least valuation | Mathlib has no ready decomposition here |

What is shared, and proved **once**:
1. the **vocabulary** (frame, allowed change, nice frame) and the **common statement shape** ("frame normalisation holds for a notion of nice");
2. the **level refinement**: block triangular for `wt` follows from triangular for a finer linear order, so each case proves only the triangular version;
3. the **product rule**: componentwise normalisation;
4. the **square-case consequences**: G = K·B, the determinant as a product of the diagonal sizes.

This keeps the course project doable and gives the RH repository one interface to call.

## 3. Vocabulary (mathematics, suggested Lean names, Mathlib pieces)

Suggested namespace: `IwasawaEngine`. Index types: rows `n` and columns `k` with `[Fintype n]`, `[Fintype k]`, `[DecidableEq k]`; levels `wt : k → α` with `[LinearOrder α]`.

| Concept | Mathematics | Suggested name | Mathlib pieces (checked) |
|---|---|---|---|
| frame | X : Matrix n k R with injective X·v ↦ … (columns independent) | `IsFrame` | `Function.Injective X.mulVec`; this is exactly the hypothesis of `Matrix.PosDef.conjTranspose_mul_self` |
| allowed change | b : GL k R whose matrix is block upper triangular for `wt` | `IsAllowed` | `Matrix.BlockTriangular` (a `Prop` on `M : Matrix m m R` and `b : m → α`), coercion `↑b` from `GL k R` |
| orthonormal frame | Xᴴ·X = 1 | `IsOrthonormalFrame` | `Matrix.conjTranspose` (notation `ᴴ`, type `\^H`) |
| primitive frame (stretch) | X has entries in O and a left inverse with entries in O | `IsPrimitiveFrame` | `ValuationRing`, `IsFractionRing`, `Matrix.GeneralLinearGroup.map` (a ring hom `R →+* S` gives `GL n R →* GL n S`) |
| normalisation holds | for every frame and every level function there is an allowed b with X·b nice | `FrameNormalization` | — |
| unitary / orthogonal | k·kᴴ = 1 | — | `Matrix.unitaryGroup`, `Matrix.mem_unitaryGroup_iff` (`A * star A = 1`), `Matrix.mem_unitaryGroup_iff'` (`star A * A = 1`) |

Allowed changes form a group-like family. Useful closure facts: `Matrix.blockTriangular_one`, `Matrix.blockTriangular_diagonal`, `Matrix.BlockTriangular.mul` (needs a `LinearOrder` on the levels), `Matrix.blockTriangular_inv_of_blockTriangular` (needs `[Invertible M]`), `Matrix.BlockTriangular.submatrix`, `Matrix.BlockTriangular.det`.

## 4. File structure (folder `Projects/Iwasawa/Engine/`)

Each file imports the previous ones. `Projects/Iwasawa/Engine.lean` (already created, header only) can become the root file that imports them all.

| File | Nodes | Content | Status |
|---|---|---|---|
| `Engine/Basic.lean` | E1–E3 | the vocabulary of section 3 and the closure facts of allowed changes | core |
| `Engine/OneColumn.lean` | E4 | warm-up: one column (k = 1) can be normalised | core, first exercise |
| `Engine/Levels.lean` | E5 | level refinement: from triangular to block triangular | core |
| `Engine/RCLike.lean` | E6–E8 | the ℝ/ℂ case through LDL of the Gram matrix | core |
| `Engine/Square.lean` | E9–E11 | square case: G = K·B, uniqueness, determinant, Goldfeld Prop. 1.2.6 | core (connects to blueprint A-02) |
| `Engine/ValuationRing.lean` | E12–E13 | the prime case by pivot induction | stretch |
| `Engine/Product.lean` | E14 | product rule | stretch |

## 5. Nodes in order, with hints

**E1 `IsFrame`, E2 `IsAllowed`, E3 `IsOrthonormalFrame`.** Definitions only. Decide the ring first: ℝ/ℂ through `[RCLike 𝕜]`. Hint: write each as a `def … : Prop`; check with `#check` that `Xᴴ * X` has type `Matrix k k 𝕜`.

**E4 one column.** If X ≠ 0 is n × 1, a nonzero scalar normalises it. Math: divide by the length √(Xᴴ·X). Pieces: `RCLike.ofReal`, `Real.sqrt`, `Real.sqrt_pos`, `Real.mul_self_sqrt` (`0 ≤ x → √x * √x = x`), `RCLike.normSq`. Practice for the types; not needed later.

**E5 level refinement.** If b is upper triangular for a linear order on the columns that refines `wt` (i < j in the order whenever wt i < wt j), then b is block upper triangular for `wt`. Hint: the order "first by `wt`, then by a fixed enumeration of `k`" (lexicographic) refines `wt`. Concept: `Prod.Lex`, `toLex`. This is the only place where blocks need thought.

**E6 Gram matrix.** For a frame X, the Gram matrix S = Xᴴ·X is positive definite. Piece: `Matrix.PosDef.conjTranspose_mul_self` (its hypothesis is exactly `Function.Injective A.mulVec`).

**E7 LDL.** For S positive definite, `LDL.lower hS`, `LDL.diag hS` satisfy `LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᴴ = S` (`LDL.lower_conj_diag`), with a lower triangular factor (`LDL.isLowerTriangular_lowerInv` for its inverse; `LDL.diag_eq_lowerInv_conj`). **Type gotcha:** LDL needs `[LinearOrder k] [WellFoundedLT k] [LocallyFiniteOrderBot k]`; `Fin m` has all three. So prove E7–E8 for `Fin m` columns first, then transport with E5 and `Matrix.reindex`.

**E8 the ℝ/ℂ theorem.** b := (Lᴴ)⁻¹·D^(−1/2) is upper triangular and X·b is orthonormal. Math check: (Xb)ᴴ(Xb) = bᴴ S b = D^(−1/2) L⁻¹ (L D Lᴴ) (Lᴴ)⁻¹ D^(−1/2) = 1. Pieces: `Matrix.conjTranspose_mul`, `Matrix.mul_assoc`, the inverse lemmas (`Matrix.mul_nonsing_inv` needs `IsUnit A.det`; `Matrix.isUnit_iff_isUnit_det`), `Matrix.diagonal`, `Matrix.diagonal_mul_diagonal`. The diagonal of D is positive (D = L⁻¹ S (L⁻¹)ᴴ with S positive definite).

**E9 square case: G = K·B.** For square X = g, X·b orthonormal means g·b is unitary, so g = (g·b)·b⁻¹ with g·b ∈ `unitaryGroup` and b⁻¹ upper triangular. Pieces: `Matrix.mem_unitaryGroup_iff'`.

**E10 uniqueness.** With a positive diagonal, the triangular factor is unique: if k₁·t₁ = k₂·t₂ then k₂⁻¹k₁ = t₂t₁⁻¹ is unitary and triangular with positive diagonal, hence 1. This is blueprint A-02's U1–U3 in new words; reuse that plan.

**E11 determinant and Goldfeld.** |det g| equals the product of the diagonal entries of the triangular factor (the "sizes"): `Matrix.det_of_upperTriangular` (for `M.IsUpperTriangular`, `M.det = ∏ i, M i i`). Goldfeld's form g = z·k·d over ℝ is a corollary (blueprint A-02, nodes F1–F4 and THM).

**E12–E13 valuation ring (stretch).** O a valuation ring with fraction field K; any two elements are comparable by divisibility: `ValuationRing.cond` (`∃ c, a * c = b ∨ b * c = a`), `ValuationRing.iff_dvd_total`. Induction on the columns: choose the entry of least valuation as pivot, clear the column against earlier ones, rescale. Worked example (prime 5): g = ((1/5, 1), (1, 0)) becomes ((1, 0), (5, −1)) with b = ((5, −1), (0, 1/5)). Related Mathlib: `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec` (Gaussian elimination over a field), `Matrix.transvection`, `Matrix.updateCol`.

**E14 product rule (stretch).** If normalisation holds in each component of a product of rings, it holds componentwise. Concept: matrices over a product ring correspond to tuples of matrices; take b in each component.

## 6. Names that do NOT exist in this Mathlib (do not use)

`Matrix.posDef_conjTranspose_mul_self_iff`, `Matrix.nonsing_inv` (use the notation `M⁻¹` and the lemmas above), `gramSchmidt` without namespace (the real one is `InnerProductSpace.gramSchmidt`, on inner product spaces, not matrices), `ValuationRing.cond'`, `Matrix.HasLeftInv`.

## 7. Connection to the RH repository

The statement shape of E8 (rectangular frame, level function, block triangular b) is the shape of `New.exists_orthonormal_mul` in the community RH repository (`src/Lib/General/LinearAlgebra/PolarDecomposition.lean:55`, over ℂ); E12–E13 match the one-ring case of `IsValuationPair.exists_isPrimitiveMatrix_mul`. Community issue: leanprover-community/riemann-hypothesis#8581. Note the version gap: the RH repository uses a newer Lean and Mathlib, so the course code is ported later.

## 8. Suggested working order

E1–E3 → E4 (first exercise in chat) → E6 → E7 → E8 for `Fin m` → E9 → E10 → E11 → E5 (blocks) → stretch E12–E14.

## 9. Study guide and first steps (added 2026-11-26, evening)

**Study guide:** `Guides/Guide06Engine.lean` (409 lines, compiles; only the six drill `sorry`s warn). Part A has 14 worked examples on facts similar to, but different from, the nodes: conjugate transpose, frame shapes, your own `def … : Prop`, block triangular matrices and their closure lemmas, diagonal matrices, positive definite matrices, the LDL instances, `GL`, unitary matrices, square roots, the lexicographic order, determinants, and two complete numerical runs (A13: g = ((3, 1), (4, 2)) through Gram matrix, LDL and b; A14: the prime 5). Part B has six drills, Part C the nodes in words, Part D a symbol and instance table, Part E the drill solutions.

**Setup facts found while preparing the guide:**
- Every engine file needs `open scoped ComplexOrder` (it gives the order on 𝕜 for `PosDef`). `Engine.lean` already has it.
- One project file can import another (`import LeanCourse26.Projects.Iwasawa.Engine.Basic`); after changing an imported file, use "Restart File" in VS Code.
- Mathlib's LDL needs the column type to have `LinearOrder`, `WellFoundedLT`, `LocallyFiniteOrderBot`: use `Fin m` first.

**First session when you are back (about 30–60 minutes):**
1. Open `Guides/Guide06Engine.lean`, read Part D, then Part A1–A4 with the cursor in the Infoview.
2. Do drills B1, B2 and B4 (Part B).
3. In the chat, write E1–E3 (the three definitions) for `Engine/Basic.lean`: decide the arguments and instances (Part C, E1–E3; Part D).
4. I compile what you write, explain Lean's messages with one hint each, and copy your working version into the file.
