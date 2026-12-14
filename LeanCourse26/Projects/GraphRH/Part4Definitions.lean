-- Name: Han
-- Project GraphRH, Part 4 of 5: the definitions (plan nodes D1, D2, A1).
-- Setup by Claude Code: this header, the imports, the namespace and the explanations in words.
-- Han writes every definition in this file.
import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Part 4: the three definitions

Precise statements: TauCeti roadmap `IharaZetaFunction`, section 5.3,
and `Docs/MathOverview.md`, section 3. Check your definitions against the edge-case table
(`Docs/MathOverview.md`, section 8) before you continue.

Each definition takes `q : ℕ` and the graph `G` and gives a `Prop`.
Setup that you need (write it yourself): the same `variable` line as in `Part3Bridge.lean`.
-/

namespace SimpleGraph

/-! ## D1: `IsRamanujan q G`

**In words.** Every adjacency eigenvalue `λ_v` with `|λ_v| ≠ q + 1` satisfies `|λ_v| ≤ 2 √q`.
Both trivial eigenvalues `q + 1` and `-(q + 1)` are exempt
(the second one occurs for bipartite graphs).

**Lean hint.** The eigenvalues are `(G.isHermitian_adjMatrix ℝ).eigenvalues v`.
`Real.sqrt q` needs the cast `(q : ℝ)`. -/

-- D1 here


/-! ## D2: `SatisfiesRiemannHypothesis q G`

**In words.** Every complex `s` with `0 < Re s < 1` and `det(1 - q ^ (-s) B) = 0`
has `Re s = 1/2`. Here `B` is `G.hashimotoMatrix ℂ` and `q ^ (-s)` is the complex power
`(q : ℂ) ^ (-s)`.

**Lean hint.** `1 - u • M` is the matrix `1 - u B`; `Matrix.det` is its determinant. -/

-- D2 here


/-! ## A1: the helper definition in the variable `u` (for example `SatisfiesAnnulusRH q G`)

**In words.** Every complex `u` with `det(1 - u B) = 0` and `1/q < |u| < 1`
has `|u| = 1 / √q`.

**Why you need it.** T1 is easier in `u`; T2 only changes the variable.
A1 is the middle step. -/

-- A1 here

end SimpleGraph
