-- Name: Han
-- Iwasawa project: the frame-normalisation engine.
-- Setup by Claude Code: only this header, the imports and the two `open` lines.
-- Han writes every definition, theorem and proof in this file.
-- Plan: LDLPlan.md (plan L-03, 2026-11-30). Order of work: A1, A2, T2 (T1 as sorry),
-- T1 (C7a-c as sorry), then C1 ... C7. End the file with `#lint` (0 problems wanted).
import Mathlib

open Matrix
-- Needed for `PosDef` over ℝ, ℂ and every `RCLike 𝕜` (it provides the order on 𝕜).
open scoped ComplexOrder
