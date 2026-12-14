-- Name: Han
-- Project GraphRH, Part 3 of 5: the bridge to TauCeti (plan nodes B1, B2, S1).
-- Setup by Claude Code: this header, the imports, the namespace and the explanations in words.
-- Han writes every statement and proof in this file.
import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular
import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Part 3: what we take from TauCeti

TauCeti (pinned commit 77a90af) already has
* the Hashimoto matrix `G.hashimotoMatrix R` (the non-backtracking edge matrix `B`),
* the factorisation of its reversed characteristic polynomial for a `(q + 1)`-regular graph:
  `charpolyRev_hashimotoMatrix_of_isRegularOfDegree`.

We need the same factorisation as a statement about the number `det(1 - u B)` for every
complex `u`, and the bound `|λ| ≤ q + 1` for the adjacency eigenvalues.

Paper proofs: `Docs/MathOverview.md`, sections 1, 2 and 4.
Before you start, open the TauCeti files and read the exact statements
(`.lake/packages/TauCeti/TauCeti/Combinatorics/SimpleGraph/Ihara/`).

Setup that you need (write it yourself): a `variable` line with a finite vertex type `V`
with decidable equality, a simple graph `G` with decidable adjacency, and a natural number `q`.
-/

namespace SimpleGraph

/-! ## B1: the real Hashimoto matrix, mapped to `ℂ`, is the complex Hashimoto matrix

**In words.** `(G.hashimotoMatrix ℝ).map (↑) = G.hashimotoMatrix ℂ`.

**Why you need it.** The adjacency eigenvalues are real (the matrix is symmetric over `ℝ`),
but the zeros `u` are complex. B1 moves the real statement to `ℂ`.

**Lean route.** `ext` (entry by entry), `Matrix.map_apply`, `hashimotoMatrix_apply`,
then `by_cases` on the condition and `simp` (Guide A10). -/

-- B1 here


/-! ## B2: the factorisation as an equation of numbers

**In words.** Let `G` be `(q + 1)`-regular with `q ≥ 1`, with `n` vertices and `e` edges.
Let `λ_v` be the real adjacency eigenvalues. For every complex `u`,
`det(1 - u B) = (1 - u ^ 2) ^ (e - n) * ∏_v (1 - λ_v u + q u ^ 2)`.

**Why it is true.** `det(1 - u B)` is the value at `u` of the polynomial `charpolyRev B`.
TauCeti factorises this polynomial. Evaluate both sides at `u`.

**Lean route.** Unfold `Matrix.charpolyRev`, then `RingHom.map_det`, `Polynomial.evalRingHom`,
`Polynomial.mapRingHom`, and the TauCeti lemma `charpolyRev_hashimotoMatrix_of_isRegularOfDegree`.
B1 changes the field from `ℝ` to `ℂ`. This is the hardest node of the bridge.
Read the exact form of the TauCeti statement first. -/

-- B2 here


/-! ## S1: every adjacency eigenvalue has `|λ_v| ≤ q + 1`

**In words.** Let `G` be `(q + 1)`-regular. For every vertex `v`,
`|(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ q + 1`.

**Why it is true.** The constant vector `1` satisfies `A 1 = (q + 1) 1`, and `A ≥ 0`.
Perron–Frobenius then bounds every eigenvalue by `q + 1`.

**Lean route.** TauCeti has the general statement `Matrix.norm_le_of_mulVec_le_smul`.
Give it the nonnegative entries, the positive vector `1`, the inequality
`A *ᵥ 1 ≤ (q + 1) • 1` (`adjMatrix_mulVec_const_apply_of_regular`), and an eigenvector over `ℂ`
(`Matrix.IsHermitian.eigenvectorBasis`, `Matrix.IsHermitian.mulVec_eigenvectorBasis`). -/

-- S1 here

end SimpleGraph
