-- Name: Han
-- Iwasawa project, warm-up chapter: blueprint node W1 (the 2 × 2 Gram matrix).
-- Setup by Claude Code: only this header, the imports and the Step 2 exploration commands.
-- Han writes every theorem and every proof in this file.
import Mathlib

open Matrix

/-! ## Step 2: explore

Calculate g·gᵀ by hand for a = 1, b = 2, c = 3, d = 4 first. Then compare with Lean's output.
Remember: Lean counts rows and columns from 0. -/

#check !![(1 : ℝ), 2; 3, 4]
#eval !![(1 : ℤ), 2; 3, 4] * (!![(1 : ℤ), 2; 3, 4])ᵀ
#eval (!![(1 : ℤ), 2; 3, 4]) 1 0

/-! ## Step 3: W1, part 1

Write your theorem below this comment.
The matrix with rows (a, b) and (c, d), times its transpose, equals the matrix
with rows (a² + b², ac + bd) and (ac + bd, c² + d²). End it with `:= by sorry`. -/

