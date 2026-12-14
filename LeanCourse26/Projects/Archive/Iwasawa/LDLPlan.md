# Iwasawa decomposition through Cholesky: the first project (plan L-03)

> **30 November 2026: the course project topic changed** to the Riemann hypothesis for regular graphs (`../GraphRH/Plan.md`). Reason: TauCeti already contains the Iwasawa decomposition (`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Iwasawa.lean`) and QR. This folder stays as background material.

> **Status: AI draft L-03, 2026-11-30.** Claude Code wrote this plan at Han's request. Han owns it.
> L-03 replaces L-02. It adds three checks: reuse, quality (Mathlib standard) and complexity (McCabe on the dependency graph).
> It contains mathematics, suggested Mathlib-style names and Mathlib names, but **no Lean statements or proofs** (course AI policy). Han writes all Lean code.
> Claude checked privately, in this course's Mathlib, that the whole plan compiles: 13 declarations, no `sorry`, and `#lint` passes (15 linters, 0 problems). That code is not shared.

## 1. The picture

G = GL_n(𝕜), with 𝕜 = ℝ or ℂ (`RCLike 𝕜`), acts on the positive definite matrices by S ↦ gᴴSg. The Gram map g ↦ gᴴg is the orbit map of 1.
- Its fibres are the cosets of the unitary group K. This is node A2.
- The triangular group already reaches every positive definite matrix. This is Cholesky, nodes C1–C7.

Together, these two facts give G = K·B, the Iwasawa decomposition.

## 2. The nodes (13), in three layers

Index type ι with `[Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [LocallyFiniteOrderBot ι]`; `Fin n` is one example. These are the hypotheses that Mathlib's LDL needs, so they are the smallest possible.

**Layer A: general facts.** These do not use LDL. Each one uses the weakest structure that is necessary.

| Node | Suggested name | Statement in words | Smallest assumptions | Uses |
|---|---|---|---|---|
| A1 | `Matrix.IsLowerTriangular.conjTranspose` | The conjugate transpose of a lower triangular matrix is upper triangular. | `LinearOrder ι`, `AddMonoid R`, `StarAddMonoid R` | — |
| A2 | `Matrix.conjTranspose_mul_self_mul_inv_eq_one` | If h is invertible and Xᴴ·X = hᴴ·h, then (X·h⁻¹)ᴴ·(X·h⁻¹) = 1. X may be **rectangular**. | `CommRing R`, `StarRing R` | — |

**Layer C: the Cholesky API.** It is built next to Mathlib's `LDL.lower` and `LDL.diag`, in the same style: a definition, then one lemma for each property.

| Node | Suggested name | Statement in words | Uses |
|---|---|---|---|
| C1 | `LDL.posDef_diag` | The diagonal factor D is positive definite (it is congruent to S). | — |
| C2 | `LDL.diagEntries_pos` | Each entry of D is positive. | C1 |
| C3 | `LDL.sqrtDiag` (definition) | δ = diag(√(re dᵢ)), as a matrix over 𝕜 | — |
| C4 | `LDL.isUnit_sqrtDiag` | δ is invertible. | C2, C3 |
| C5 | `LDL.conjTranspose_sqrtDiag_mul_self` | δᴴ·δ = D | C2, C3 |
| C6 | `LDL.cholesky` (definition) | R = δ·Lᴴ | C3 |
| C7a | `LDL.isUpperTriangular_cholesky` | R is upper triangular. | A1, C6 |
| C7b | `LDL.isUnit_cholesky` | R is invertible. | C4, C6 |
| C7c | `LDL.conjTranspose_cholesky_mul_self` | **Cholesky:** Rᴴ·R = S | C5, C6 |

**Layer T: the theorems.**

| Node | Suggested name | Statement in words | Uses |
|---|---|---|---|
| T1 | `Matrix.exists_isUpperTriangular_conjTranspose_mul_self_eq_one` | **Matrix Gram–Schmidt:** if X (m × ι, rectangular) has injective `mulVec`, then there is an invertible upper triangular b with (X·b)ᴴ(X·b) = 1. | A2, C6, C7a–c |
| T2 | `Matrix.exists_mem_unitaryGroup_mul_isUpperTriangular` | **Iwasawa (QR):** every invertible square g is k·R, with k ∈ `unitaryGroup` and R upper triangular. | T1 only |

**Proof of T1.** gᴴg is positive definite, so Cholesky gives gᴴg = RᴴR. A2 with h = R shows that X·R⁻¹ is orthonormal, and R⁻¹ is upper triangular. ∎
**Proof of T2.** Apply T1 to X = g. Then k = g·b is unitary, and g = k·b⁻¹. ∎

## 3. Complexity check (McCabe)

Graph: the nodes are the 13 declarations. An edge from P to Q means that the statement or proof of P uses Q. The tool measured the graph from the compiled private file.

| Measure | Value | Limit |
|---|---|---|
| Nodes N | 13 | — |
| Edges E | 19 | — |
| Connected components P | 1 | — |
| **Graph McCabe M = E − N + 2P** | **8** | < 15 |
| Largest fan-in of one node (T1) | 5 | — |
| McCabe of each proof (goal branches + 1) | 1 or 2 | — |
| Longest proof | 7 lines (C5, T1) | — |

A design choice keeps M low: T2 uses T1 only, so the square case is a corollary of the rectangular case. The earlier design, where T2 used the Cholesky nodes directly, had M = 9 or more.

## 4. Quality check (Mathlib standard)

| Rule | How the plan follows it |
|---|---|
| Names describe the conclusion | For example, `isUnit_cholesky` and `conjTranspose_cholesky_mul_self`. Dot notation where Mathlib uses it (`IsLowerTriangular.conjTranspose`). |
| Existing vocabulary only | `IsUpperTriangular`, `IsLowerTriangular`, `IsUnit`, `PosDef`, `unitaryGroup`, ᴴ. No new predicates. |
| Smallest assumptions | A1 and A2 do not need 𝕜. The LDL nodes use exactly the LDL hypotheses. |
| API style | A definition plus one lemma for each property, like Mathlib's `LDL` file |
| Docstrings | a docstring on every definition and on every main theorem |
| Linter | `#lint` at the end of the file must report 0 problems. The private check had 0. |
| Compile time | The full private file takes about 22 seconds, most of it for `import Mathlib`. |

**Mathlib does not have these yet** (checked in the course Mathlib): A1, C1, C2, the Cholesky factor C3–C7, T1 and T2. These are candidates for later Mathlib pull requests. That path brings the matrix part of the RH repository closer to Mathlib.

## 5. Reuse check

| Node | Reused later by |
|---|---|
| A1 | every triangular argument: the ℂ engine, uniqueness and the valuation-ring case |
| A2 | T1, T2, uniqueness, and every "same Gram matrix" argument, over any commutative star ring |
| C1–C7 | the ℂ case at no extra cost (same nodes), and the RH repository, whose decompositions work over ℂ (`PolarDecomposition.lean`) |
| T1 | the engine nodes E6–E8: these are T1. The block version E5 follows when T1 is applied with a refined order on ι. |
| T2 | Goldfeld's form g = n·a·k (apply T2 to g⁻¹), and the uniqueness and determinant nodes |

**Not reused:** the valuation-ring case (E12–E13) needs its own pivot induction. It reuses only A1 and Mathlib's triangular closure lemmas.

## 6. Order of work

A1 → A2 → T2 (with T1 as `sorry`) → T1 (with C7a–c as `sorry`) → C1 … C7.
This order puts the main theorems first, and every later step fills a `sorry` that is already in use.
Write each node in the chat. I compile it, explain each Lean message with one hint, and copy your working version into `Engine.lean`.

## 7a. TauCeti and the Mathlib standard (added 2026-11-30)

**Decision (Han, 2026-11-30):** the project stays on the course Mathlib. The aim is to write the content that the AI-maintained library TauCeti already has, but to the real Mathlib standard, so that it can later become a Mathlib pull request.

**Facts.** Mathlib master (8013ce5, 2026-11-30) has no Cholesky theorem. TauCeti (`TauCeti/Analysis/Matrix/LDL.lean`, 146 lines) has `LDL.diagEntries_pos`, the unitriangular facts `LDL.lowerInv_apply_diag` and `LDL.lower_apply_diag`, Cholesky with a positive diagonal, and the normalisation Pᴴ·S·P = 1. The RH repository uses TauCeti.

**Comparison with the Mathlib review standard.** Line numbers refer to the TauCeti file at commit 6d810e58e9.

| Mathlib standard | TauCeti | Plan L-03 |
|---|---|---|
| Data as a definition with an API (like `LDL.lower` and `LDL.diag`) | Only existential statements. The factor R cannot be named or reused. | `LDL.sqrtDiag` and `LDL.cholesky` are definitions, with one lemma for each property (C3–C7). |
| No duplicated arguments | Two independent constructions of the same fact: B = √D·Lᴴ (26-line proof, lines 78–103) and P = Lᴴ·D^(−1/2) (31-line proof, lines 114–144). "Lᴴ is upper triangular" is proved inline twice (lines 95 and 134–137). | Each fact is proved once. Lᴴ upper is A1. The normalisation is T1, derived from Cholesky through A2. |
| Small proofs that are easy to review | Two monolithic proofs with `set … with`, `calc` and local facts | Every proof has at most 7 lines and McCabe 1–2 (section 3). |
| No local instances in proofs | Line 118 creates a `LocallyFiniteOrderBot` instance inside a proof. | Explicit typeclass assumptions on the statement |
| Smallest assumptions | A1's content is inline, with RCLike assumptions. | A1 needs only `AddMonoid` and `StarAddMonoid`. A2 needs only a commutative star ring. |
| General statement shape | Square S only | T1 covers rectangular frames; the square case is T2. |

**What TauCeti does better, and the plan takes over:**
- **Positive diagonal of R.** It needs that L is unitriangular (TauCeti proves `LDL.lowerInv_apply_diag` through a Gram–Schmidt lemma that is not in the course Mathlib). In the plan, this is the new stretch node **C8** `LDL.cholesky_apply_diag_pos`: Rᵢᵢ = √dᵢ > 0. Proof idea: the coordinate i of the i-th Gram–Schmidt vector is 1 (`gramSchmidt_def''`; by `gramSchmidt_triangular`, the earlier vectors use only earlier coordinates). Caution: LDL uses its own inner product, so the proof needs the same two `let` lines as Mathlib's LDL file. C8 is needed for uniqueness.
- **Uniqueness.** TauCeti has `IsLowerTriangular.eq_of_mul_transpose_self_eq` over an ordered field (transpose only). The Mathlib-standard form is over `RCLike 𝕜` with ᴴ. This is a later node (U1–U3 of blueprint A-02).
- **The `simp` attribute** on the diagonal-entry lemmas, which is right for lemmas of the form "entry = 1".

**Rules for each node that Han writes (Mathlib review checklist):**
1. Choose a name from the conclusion; check it against the naming convention.
2. Use the smallest assumptions; put them in `variable`, not in local instances.
3. Write a definition plus lemmas, not an existential statement, for data.
4. Write each fact once; if a proof repeats a step, make that step a lemma.
5. Keep each proof short (at most about 10 lines) with no non-terminal `simp`.
6. Write a docstring for each definition and main theorem, and a module docstring with "Main results".
7. End the file with `#lint`, with 0 problems.

**Porting notes for a later Mathlib pull request.** In the course Mathlib, `LDL` needs `WellFoundedLT`. In newer Mathlib and in TauCeti it does not. Remove that assumption when porting. Mathlib master also has the toolchain v4.37.0-rc1. A pull request needs Han's explicit decision each time.

## 7. Later extensions (not now)

| Extension | Plan |
|---|---|
| Uniqueness | K ∩ B⁺ = {1}, so G/K ≅ positive definite matrices ≅ B⁺ (blueprint A-02, U1–U3). |
| Goldfeld's form | g = n·a·k (blueprint A-02, F1–F4) |
| Level blocks, the prime case, products | `EngineBlueprint.md` (E5, E12–E14) |
