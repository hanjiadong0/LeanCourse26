# Project GraphRH: the Riemann hypothesis for regular graphs

Start here. The folder has three kinds of files.

## 1. Your Lean files (you work only in these)

Work through them in this order. Each file explains every node in words.
You write the Lean statement and the proof below each explanation, at the line `-- Q1 here`, `-- C1 here`, and so on.

| Order | File | Nodes | What it is about |
|---|---|---|---|
| 1 | `Part1Quadratic.lean` | Q1, Q3, Q2 | one real quadratic `1 - l u + q u²` (no graphs) |
| 2 | `Part2ComplexPower.lean` | C1, C2, C3 | the change of variables `u = q^(-s)` (no graphs) |
| 3 | `Part3Bridge.lean` | B1, B2, S1 | the TauCeti factorisation and the eigenvalue bound |
| 4 | `Part4Definitions.lean` | D1, D2, A1 | the definitions `IsRamanujan`, `SatisfiesRiemannHypothesis`, the annulus form |
| 5 | `Part5MainTheorem.lean` | T1, T2, T3 | the main theorem; it imports Parts 1 to 4 |

Part 5 uses the built versions of Parts 1 to 4. After you change a part, run, for example,
`lake build LeanCourse26.Projects.GraphRH.Part1Quadratic`, or click "Restart File" in Lean.

## 2. Practice: `Guides/`

`Guides/Guide01GraphRH.lean`: worked examples and drills on facts that are similar to the nodes. It is not part of the project.

## 3. Reading material: `Docs/`

| File | Read it when |
|---|---|
| `Docs/MathOverview.md` | you want the mathematics of a node on paper |
| `Docs/Plan.md` | you want the Lean hints, the order of work, or the practical points |
| `Docs/index.html` | you want the clickable dependency graph (opens `blueprint.html`) |
| `Docs/DescriptionDraft.md` | at the end: the skeleton for `Projects/Description.md` |
