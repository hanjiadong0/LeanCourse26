# The Riemann hypothesis for regular graphs (Ihara's theorem): project plan G-01

> **Status: AI draft G-01, 30 November 2026; node F dropped on 30 November 2026 (Han's decision, see section 1).** Claude Code wrote this plan at Han's request. Han owns it.
> It contains mathematics, suggested names, Mathlib and TauCeti names, and hints. It contains **no Lean statements or proofs** of project nodes (course rule, `Project2.md` line 64). Han writes all Lean code.
> Basis: TauCeti commit 77a90af (Mathlib 31ce06ea, Lean v4.37.0-rc1). Your tutor allowed TauCeti as a dependency.
> Claude checked privately that the nodes B1, B2, Q1, Q2, Q3 and C1–C3 compile on TauCeti's Mathlib (only C2 in one direction). On 30 November 2026 Claude also checked S1 and T1 privately (both directions, no `sorry`; about 35 and 85 lines in a dense style). That code is not shared. T2 and T3 were not checked; they combine the checked nodes.
> **Hints from the S1/T1 check (no code):** for S1, take the eigenvector `eigenvectorBasis v` (with `Matrix.IsHermitian.mulVec_eigenvectorBasis`), view it as a complex vector, and use `adjMatrix_mulVec_const_apply_of_regular` for A𝟙 = (q+1)𝟙. For T1, first prove a small lemma "det(1 − uB) = 0 ⟺ (1 − u²)^(e−n) = 0 ∨ ∃ v, f_{λ_v}(u) = 0" (B2 with `mul_eq_zero` and `Finset.prod_eq_zero_iff`); both directions of T1 use it. `eq_zero_of_pow_eq_zero` handles the power factor.
> **Lean version note:** this Mathlib (Lean v4.37.0-rc1) deprecates `push_neg`; write `push Not at h` instead.

## 1. The theorem

Let G be a finite (q+1)-regular simple graph with q ≥ 2. Let B be its Hashimoto (non-backtracking) matrix, and let λ_v be its adjacency eigenvalues.

**Main theorem (Ihara; Terras, Theorem 3).** G is **Ramanujan** (every λ_v with |λ_v| ≠ q+1 has |λ_v| ≤ 2√q) if and only if its zeta function satisfies the **Riemann hypothesis**: every s ∈ ℂ with 0 < Re s < 1 and det(1 − q^(−s)·B) = 0 has Re s = 1/2.

**Not in scope: the functional equation (former node F).** A TauCeti agent proved it on 28 November 2026 (TauCeti PR 48437, `SimpleGraph.det_one_sub_smul_hashimotoMatrix_functional_equation_of_isRegularOfDegree`, roadmap target 5.2). That is newer than the pinned commit 77a90af. Han dropped it from the project on 30 November 2026, so that the project contains only mathematics that no library has yet. The talk can mention it as related work.

**Source of the statements.** The human-written TauCeti roadmap `IharaZetaFunction`, §5.3, and its `Suggested.lean` (`C:\Dev\repos\TauCetiRoadmap\TauCetiRoadmap\IharaZetaFunction\`). Write your own Lean statements, and name this source in `Description.md`.

## 2. Why the proof is elementary

TauCeti already proves (`SimpleGraph.charpolyRev_hashimotoMatrix_of_isRegularOfDegree`):

  det(1 − X·B) = (1 − X²)^(e−n) · ∏_v (1 − λ_v·X + q·X²).

So the zeros of det(1 − uB) are ±1 and, for each v, the two roots of 1 − λ_v·u + q·u², whose product is 1/q. With u = q^(−s), the strip 0 < Re s < 1 is the annulus 1/q < |u| < 1, and the line Re s = 1/2 is the circle |u| = q^(−1/2). Three cases:

| Case | Roots of 1 − λu + qu² | Effect on the Riemann hypothesis |
|---|---|---|
| \|λ\| = q+1 | ±1 and ±1/q | outside the open annulus: no effect |
| \|λ\| ≤ 2√q | complex conjugates, or one double real root; modulus q^(−1/2) | on the circle: good |
| 2√q < \|λ\| < q+1 | two distinct real roots in (1/q, 1) with product 1/q | one of them is not on the circle: the Riemann hypothesis fails |

Every eigenvalue has |λ| ≤ q+1, because A·𝟙 = (q+1)·𝟙 (Perron–Frobenius).

## 3. The nodes

Layers: B (bridge to TauCeti), Q (real quadratics, general), C (change of variables, general), T (the theorems).

| Node | Suggested name | Statement in words | Proof idea | Mathlib / TauCeti names |
|---|---|---|---|---|
| B1 | `SimpleGraph.hashimotoMatrix_map_ofReal` | The real Hashimoto matrix, mapped to ℂ, is the complex Hashimoto matrix. | entry by entry; split the `if` | `Matrix.map_apply`, `SimpleGraph.hashimotoMatrix_apply` |
| B2 | `SimpleGraph.det_one_sub_smul_hashimotoMatrix` | For u ∈ ℂ: det(1 − u·B) = (1 − u²)^(e−n)·∏_v(1 − λ_v·u + q·u²). | det(1 − u·B) is the image of `charpolyRev` under "map to ℂ, then evaluate at u"; then use TauCeti's factorisation | `Matrix.charpolyRev`, `RingHom.map_det`, `Polynomial.evalRingHom`, `Polynomial.mapRingHom`, TauCeti `charpolyRev_hashimotoMatrix_of_isRegularOfDegree` |
| Q1 | `normSq_eq_inv_of_sq_le` (choose your own) | For real λ, q > 0 with λ² ≤ 4q: every complex root u of 1 − λu + qu² has \|u\|² = 1/q. | Take real and imaginary parts. If Im u ≠ 0, the imaginary part forces 2q·Re u = λ. If Im u = 0, the root is a double real root. | `Complex.normSq_apply`, `Complex.mul_re`, `Complex.mul_im`, `by_cases`, `calc`, `field_simp`, `linarith` |
| Q2 | (choose) | For real λ, q ≥ 2 with 4q < λ² and \|λ\| < q+1: some real root u of 1 − λu + qu² has 1/q < \|u\| < 1 and \|u\| ≠ q^(−1/2). | Let f(u) = 1 − λu + qu² with λ > 0 (the other sign by u ↦ −u). Then f(1/q) > 0 and f(1) > 0, the vertex λ/(2q) lies in (1/q, 1), and the minimum value 1 − λ²/(4q) is < 0. So both roots lie in (1/q, 1); they are distinct, and their product is 1/q. Lean route: put d = √(λ² − 4q) > 0, so the roots are (λ ∓ d)/(2q); show d < λ − 2 and d < 2q − λ by comparing squares; if (λ − d)/(2q) = q^(−1/2), take the other root. | `Real.sqrt`, `Real.mul_self_sqrt`, `Real.sqrt_pos`, `div_lt_div_iff₀`, `div_lt_one`, `calc`, `by_contra`, `mul_le_mul` |
| Q3 | (choose) | If \|λ\| = q+1, then 1 − λu + qu² = (1 − εu)(1 − εqu) with ε = ±1, so its roots are ε and ε/q. | `ring` after rewriting λ = ε(q+1) | — |
| S1 | (use TauCeti) | Every adjacency eigenvalue has \|λ_v\| ≤ q+1. | Perron–Frobenius with the vector 𝟙 | TauCeti `Matrix.norm_le_of_mulVec_le_smul`, `Matrix.IsHermitian.eigenvalues` |
| C1 | (choose) | \|q^(−s)\| = q^(−Re s) for q > 0. | — | `Complex.norm_cpow_eq_rpow_re_of_pos` |
| C2 | (choose) | 0 < Re s < 1 ⟺ 1/q < \|q^(−s)\| < 1; and Re s = 1/2 ⟺ \|q^(−s)\| = q^(−1/2) (for q > 1). | C1 and monotonicity of t ↦ q^(−t) | `Real.rpow_lt_rpow_left_iff`, `Real.rpow_natCast` |
| C3 | (choose) | Every u ≠ 0 is q^(−s) for s = −log u / log q (q > 1). | — | `Complex.exp_log`, `Complex.cpow_def` |
| A1 | e.g. `SatisfiesAnnulusRH` | Helper definition: every zero u of det(1 − uB) with 1/q < \|u\| < 1 has \|u\| = q^(−1/2). | definition | — |
| D1 | `IsRamanujan` | Definition: every λ_v with \|λ_v\| ≠ q+1 has \|λ_v\| ≤ 2√q (both ±(q+1) are exempt). | definition | `Matrix.IsHermitian.eigenvalues`, `SimpleGraph.isHermitian_adjMatrix` |
| D2 | `SatisfiesRiemannHypothesis` | Definition: every s with 0 < Re s < 1 and det(1 − q^(−s)·B) = 0 has Re s = 1/2. | definition | complex power `(q : ℂ) ^ (-s)` |
| T1 | (choose) | For q ≥ 2: IsRamanujan ⟺ SatisfiesAnnulusRH. | B2 splits the zeros; Q1 (⇒), Q2 and S1 (⇐), Q3 for the exempt case | B2, Q1, Q2, Q3, S1, A1, D1 |
| T2 | (choose) | SatisfiesAnnulusRH ⟺ SatisfiesRiemannHypothesis. | C1–C3 | C1, C2, C3, A1, D2 |
| T3 | `isRamanujan_iff_satisfiesRiemannHypothesis` | **Main theorem.** | T1 and T2 | T1, T2 |

## 4. Order of work

1. **Q1, Q3, then Q2.** These are pure algebra about one real quadratic. They are the best place to practise the Mathlib style.
2. **C1, C2, C3.** These are general facts about complex powers.
3. **B1, B2.** This is the bridge to TauCeti.
4. **D1, D2, A1**, then **T3 first with T1 and T2 as `sorry`**: this shows the structure of the main proof early.
5. **T1, T2.**
6. Stretch goal: an example, the complete graph K₄ (q = 2) is Ramanujan.

## 5. Checks before you start (they keep the statements right)

| Check | Why it matters |
|---|---|
| q ≥ 2 is needed: the 5-cycle C₅ (q = 1) is Ramanujan, but q^(−s) = 1 for every s and det(1 − B) = 0. | The main theorem is false for q = 1. |
| Both +(q+1) and −(q+1) must be exempt: K₃,₃ has the eigenvalue −3, and its zeros −1, −1/2 lie outside the annulus. | Exempt only +(q+1), and the main theorem is false for bipartite graphs. |
| Connectivity is not needed: K₄ ⊔ K₄ satisfies both properties. | Do not add a connectivity hypothesis. |

(All three come from the roadmap §5.3.)

## 6. Quality and complexity

**Complexity (McCabe on the dependency graph).** There are 14 project nodes: B1, B2, Q1–Q3, C1–C3, A1, D1, D2 and T1–T3 (S1 is TauCeti's and is not counted). The edges are B2→B1; T1→B2, Q1, Q2, Q3, A1, D1; T2→C1, C2, C3, A1, D2; T3→T1, T2; C2→C1. That gives E = 15, N = 14, P = 1, so **M = E − N + 2P = 3** (limit 15).

**Reuse.** Q1–Q3 are general facts about real quadratics, and C1–C3 are general facts about complex powers. All six are candidates for Mathlib. B2 is the bridge that every later result about regular graphs needs.

**Mathlib review checklist** (from the archived Iwasawa plan, `../Archive/Iwasawa/LDLPlan.md`, section 7a):
1. Name each lemma after its conclusion.
2. Use the smallest assumptions.
3. Write each fact once.
4. Keep proofs short, with no non-terminal `simp`.
5. Write docstrings, and a module docstring with "Main results".
6. End the file with `#lint`.

## 7. Talk (15–20 minutes) and `Description.md`

| Talk part | Content |
|---|---|
| The mathematics | Ihara zeta as the zeta function of a graph; the analogy with Weil's Riemann hypothesis for curves |
| Tricky definitions | `IsRamanujan` (why both signs are exempt); the Riemann hypothesis through `q^(−s)` |
| Harder than expected | probably B2 (the coercions ℝ → ℂ) and Q2 (the case split on the sign of λ) |
| Useful tactics | the lecture tactics: `calc`, `gcongr`, `by_cases`, `obtain`, `field_simp`, `push_cast` (Guide section 0) |

`Description.md` must say: the main results, any remaining `sorry`, the references (Terras; the TauCeti roadmap `IharaZetaFunction`; TauCeti's Ihara files), and the AI use (Claude Code: plan, explanations and hints; no project code).

## 8. Files of the project

Start page: `GraphRH/README.md`.

| Where | File | Content |
|---|---|---|
| `GraphRH/` | `Part1Quadratic.lean` | your Lean file for Q1, Q3, Q2 (explanations in words; you write the Lean code) |
| `GraphRH/` | `Part2ComplexPower.lean` | your Lean file for C1, C2, C3 |
| `GraphRH/` | `Part3Bridge.lean` | your Lean file for B1, B2, S1 |
| `GraphRH/` | `Part4Definitions.lean` | your Lean file for D1, D2, A1 |
| `GraphRH/` | `Part5MainTheorem.lean` | your Lean file for T1, T2, T3 and the stretch goal; it imports Parts 1–4 |
| `GraphRH/Docs/` | `Plan.md` | this plan |
| `GraphRH/Docs/` | `MathOverview.md` | the complete mathematics on paper (no Lean) |
| `GraphRH/Docs/` | `blueprint.html` (open `index.html`) | interactive overview with the dependency graph |
| `GraphRH/Docs/` | `DescriptionDraft.md` | skeleton for `Projects/Description.md` |
| `GraphRH/Guides/` | `Guide01GraphRH.lean` | study guide: worked examples A1–A13, drills B1–B6, solutions |

## 9. Practical points

- The course fork now depends on TauCeti (in `lakefile.toml`); see the commit message. A compile test found no new errors in the course files.
- TauCeti's worker agents respect only claims on the TauCeti board. The intention [TauCetiProject/TauCetiRoadmap#3329](https://github.com/TauCetiProject/TauCetiRoadmap/issues/3329) claims roadmap target 5.3 for you until 31 January 2027 (renew with a comment `claim <date>`, at most 90 days ahead). The earlier Mathlib-board intention (project-intentions #58) is closed.
- Update the topic in the sciebo table, and ask your tutor to approve the new topic.
