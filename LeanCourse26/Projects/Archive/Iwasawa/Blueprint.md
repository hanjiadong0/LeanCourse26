# Blueprint: Iwasawa decomposition of GL(n, ℝ)

> **30 November 2026: the course project topic changed** to the Riemann hypothesis for regular graphs (`../GraphRH/Plan.md`). Reason: TauCeti already contains the Iwasawa decomposition (`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Iwasawa.lean`) and QR. This folder stays as background material.

> **Status: AI draft v2.3 (updated 2026-11-30).** Claude Code wrote this file and `blueprint.html` on 2026-10-19 at Han's request.
> A multi-agent review checked and corrected the draft on the same day. A real Lean `#check` confirmed every Mathlib name.
> Han owns both files. They contain mathematics, Mathlib pointers and hints, but no Lean proofs and no complete Lean definitions or statements.

The blueprint is the interactive page `blueprint.html` in this folder (sheet A-02, revision 3, 2026-11-30).
It replaces the first Markdown draft (A-01, scope n = 2), which Han rejected on 2026-10-19.

## Update 2026-11-30: the first project is the Cholesky route (plan L-03)

Han chose a shorter first step: `LDLPlan.md`, plan L-03. In `blueprint.html` it is the first lane ("First project · Cholesky route (L-03)") and the learning-path phase "L".

| Layer | Nodes | Content |
| --- | --- | --- |
| A, general | A1, A2 | Lᴴ of a lower triangular L is upper triangular. The same Gram matrix implies that X·h⁻¹ is orthonormal. |
| C, the Cholesky API | C1–C7 | D is positive definite, δ = √D, R = δ·Lᴴ, Rᴴ·R = S |
| T, the theorems | T1, T2 | T1: matrix Gram–Schmidt for rectangular frames. T2: G = K·B. |

Checks: 13 nodes in Mathlib style over ℝ and ℂ. The McCabe complexity of the dependency graph is 8. A private compile check of the route in this course's Mathlib passed, with `#lint` clean.
The earlier route (F1–F4, U1–U5, THM below) stays as the later route to Goldfeld's z·k·d. The frame engine (`EngineBlueprint.md`, E1–E14) is a later extension.

## Scope (chosen by Han)

| Part | Content | Priority |
| --- | --- | --- |
| Warm-up | n = 2: Gram matrix, explicit coordinates, link to the upper half-plane | Optional, first Lean practice |
| Core | Goldfeld, Proposition 1.2.6: every g ∈ GL(n, ℝ) is z·k·d; z is unique; k and d are unique up to ±1 | Required |
| Stretch | hⁿ ≃ GL(n, ℝ) ⧸ (O(n)·Zₙ), and the action of GL(n, ℤ) on hⁿ (Prop. 1.2.10) | If time remains |
| Out | Siegel sets (§1.3) | — |

## Node list (details in `blueprint.html`)

| Lane | Nodes |
| --- | --- |
| Mathlib foundation | M1 GL(n, ℝ), M2 O(n), M3 triangular, M4 diagonal and scalar, M5 positive definite, M6 LDL, M7 inverse, transpose and invertibility rules, M8 quotients and actions, M9 2 × 2 tools, M10 Gram–Schmidt |
| Warm-up n = 2 | W1 Gram matrix, W2 triangular step, W3 coordinates, W4 (x, y) = g·i |
| Vocabulary | D1 Uₙ, D2 Yₙ, D3 hⁿ, D4 Zₙ |
| Toolkit | T1 products, T2 inverses, T3 transpose and upper ∩ lower, T4 Uₙ is a group (optional), T5 split T = x·t, T6 sign matrix, G1 g·gᵀ is positive definite, G2 orthogonal correction, H1 basic facts about points of hⁿ |
| Engine | U1 key lemma, U2 shape of z′⁻¹z, F1 h = L·m, F2 g = T·k₀, F3 g = x·a·k, F4 normalize |
| Theorems | E existence, U3 z is unique, U4 k and d up to sign, U5 coordinates (optional) |
| Results | THM Prop. 1.2.6, Q1 subgroup H, Q2 hⁿ ≃ GL ⧸ H, Q3 GL(n, ℤ) action |

## Study guides (Lean files in `Guides/`)

Each guide is a self-contained Lean file with remarks: worked examples from the LeanCourse25 and
LeanCourse26 lectures (complete proofs, copied as compiling code), drills with `sorry`, the project
nodes in words (Part C), the drill solutions (Part E) and the Lean hints of the nodes (Part F, or
inside Part C). The guides contain no Lean statement or proof of a project node.
All six files compile with Mathlib v4.35.0-rc3 (2026-10-21; the only warnings are the drill `sorry`s).

| File | Phase | Nodes |
| --- | --- | --- |
| `Guides/Guide00LeanBasics.lean` | Lean basics | prepares W1 |
| `Guides/Guide01Warmup2x2.lean` | 0, warm-up | W1–W4 |
| `Guides/Guide02Vocabulary.lean` | 1, definitions | D1–D4 |
| `Guides/Guide03Toolkit.lean` | 2, toolkit | T1–T6, G1, G2, H1 |
| `Guides/Guide04EngineProp126.lean` | 3, engine and main theorem | U1–U5, F1–F4, E, THM |
| `Guides/Guide05Stretch.lean` | 4, stretch | Q1–Q3 |

## Existence route in one paragraph

Apply Mathlib's LDL decomposition to the Gram matrix of h := (gᵀ)⁻¹, which is (g·gᵀ)⁻¹.
With the square roots of the positive diagonal entries, this gives h = L·m with L lower triangular and m orthogonal (F1, using G2).
The transpose-inverse turns this into g = T·k₀ with T := (Lᵀ)⁻¹ upper triangular (F2).
A sign matrix makes the diagonal of T positive (F3), and the last diagonal entry becomes the scalar d (F4).

Reference: D. Goldfeld, *Automorphic Forms and L-Functions for the Group GL(n, ℝ)*, §1.2.
