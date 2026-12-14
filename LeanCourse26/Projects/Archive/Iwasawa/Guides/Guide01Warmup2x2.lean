-- Guide 01: Warm-up with 2 x 2 matrices (W1-W4). AI-written study guide (Claude Code, 2026-10-21).
-- It contains worked examples from the LeanCourse lectures, drills and their solutions.
-- It contains no Lean statement or proof of a project node.
-- Han writes all project code in the project files.
import Mathlib

open Matrix

namespace Guide01

/-!
# Guide 01: Warm-up with 2 x 2 matrices (W1-W4)

## How to use this file

1. Read this file from top to bottom.
2. Put the cursor on a line. Then read the Infoview on the right side of VS Code.
   The Infoview shows the goal at the cursor.
3. In Part A, put the cursor on each tactic line, one line after the other.
   Compare the goal in the Infoview with the remark next to the line.
4. In Part B, replace each `sorry` with your own tactics.
5. Compare your drill proofs with Part E only after you tried.
6. Read Part C for your project nodes. Write all project code in `Warmup.lean`.
7. If Lean shows a red error in this file, send the line and the message to Claude.

## What you can do after this guide

* Write a real matrix in Lean and read its entries. Lean counts rows and columns from 0.
* Use the transpose `ᵀ`, and write an entry of a matrix product as a sum.
* Prove that two functions or two matrices are equal, entry by entry, with `ext` and
  `fin_cases`.
* Finish a calculation with `simp`, `ring`, `field_simp`, `positivity` or `nlinarith`.
* Prove that two complex numbers are equal through their real parts and imaginary parts.
* Read the Mathlib names for the identity matrix, the matrix inverse and the upper half-plane.

## The AI policy and this file

The LeanCourse26 AI policy (syllabus.pdf, page 2) permits AI explanations of Lean concepts and
tactics, and hints. It does not permit AI-written proofs of project work.
So this file gives no Lean statement, definition or proof of a project node.

The worked examples in Part A come from the course lecture files.
The drills in Part B and their solutions in Part E are AI-written practice on other problems.
Do not copy drill code into project files. Han is responsible for all project code.
-/

/-!
## Words and symbols

Learn these words first.
* A **type** is a collection of objects of one kind, for example `ℝ`, `ℕ` or `Fin 2`.
  The notation `x : ℝ` means "x has the type ℝ". So x is a real number.
* The **Infoview** is the panel on the right side of VS Code.
* A **goal** is the statement that you must still prove. The Infoview shows the goal after `⊢`.
* A **hypothesis** is a fact that you can use. The Infoview shows the hypotheses above `⊢`.
  The list of hypotheses is the **context**.
* A **tactic** is a command that changes the goal.
* A **lemma** is a proved statement with a name.
* **Mathlib** is the large library of mathematics for Lean. Many lemmas come from Mathlib.
* An **index** is a number that selects a row, a column or an entry, like i and j in `A i j`.

To type a symbol, type a backslash, then the abbreviation, then a space.
The abbreviations come from the installed Lean 4 extension (version 0.0.240).

  Lean                      Meaning                                       How to type it
  ------------------------  --------------------------------------------  -------------------------
  ℝ  ℤ  ℕ  ℂ                the real numbers, the integers, the natural   \R  \Z  \N  \C
                            numbers, the complex numbers
  Fin 2                     the type with exactly two elements, 0 and 1;  normal keys
                            Lean uses it to number rows and columns
  Matrix (Fin 2) (Fin 2) ℝ  the type of real 2 × 2 matrices; the first    \R for ℝ
                            Fin 2 numbers the rows, the second Fin 2
                            numbers the columns
  !![a, b; c, d]            a matrix literal: the matrix written out      normal keys
                            entry by entry, with the rows (a, b) and
                            (c, d); a comma separates entries, and a
                            semicolon separates rows
  ![x, y, z]                a vector: the function on Fin 3 with the      normal keys
                            values x, y, z
  A i j                     the entry of A in row i and column j;         normal keys
                            A 0 0 is the top-left entry
  Aᵀ                        the transpose of A: rows become columns;      \^T
                            it needs the line open Matrix at the top
  A.det                     the determinant of a square matrix A (also    normal keys
                            written Matrix.det A)
  ∑ i, f i                  the sum of f i over all i of the type         \sum
  ∈                         "is an element of"; in ∑ i ∈ range n, f i,    \in
                            the index i runs through range n
  fun x ↦ e                 the function that sends x to e                \mapsto
  →                         ℝ → ℝ is the type of functions from ℝ to ℝ    \to
  by                        starts a proof with tactics: := by tactic     normal keys
  ∀ x, P x                  "for all x, P x"                              \forall
  Prop                      the type of statements; p : Prop means that   normal keys
                            p is a statement
  x ^ n                     x to the power n                              normal keys
  section ... end           a part of the file; variable and open lines   normal keys
                            stop at its end
  namespace N ... end N     puts N. in front of each new name inside      normal keys
  variable (x : ℝ)          declares x for the later lines of the         normal keys
                            section
  open N                    lets you write f instead of N.f               normal keys
  ≠  ≤  ≥  <                not equal, less or equal, greater or equal,   \ne  \le  \ge  <
                            less than
  ¬                         "not"                                         \not
  ∧                         "and"                                         \and
  ↔                         "if and only if"                              \iff
  √x                        the square root of x                          \sqrt
  |x|                       the absolute value of x (also abs x); write   see the note below
                            the bars directly next to x
  A⁻¹                       the inverse of A (only in W3)                 \inv
  z.re  z.im  Complex.I     the real part of z, the imaginary part of z,  normal keys
                            and the number i
  c • A  g • z              c • A: the number c times the matrix A (W3);  \smul
                            g • z: g acts on the point z (W4)
  ↑                         in the Infoview: a coercion; Part A explains  \uparrow
                            it in the skill for W4                        (you only read it)
  ℍ                         the upper half-plane (W4); it needs the line  \H
                            open scoped UpperHalfPlane
  ⟨a, b⟩                    angle brackets: a pair, for example in        \<  \>
                            obtain ⟨hp, hq⟩ := h; the Infoview can show
                            a value of Fin 2 as ⟨0, ⋯⟩
  ←                         in rw [← h]: use the equation h from right    \l
                            to left
  ·                         a bullet: work on the next goal only          \.
  <;>                       run the next tactic on every goal that the    normal keys
                            previous tactic made
  ⊢                         in the Infoview: the text after ⊢ is the      \vdash (you only read it)
                            current goal
  ⋯                         in the Infoview: Lean hides a proof here      \cdots (you only read it)
  example  theorem  lemma   example states and proves a fact without a    normal keys
                            name; theorem and lemma give the fact a
                            name, so that you can use it later
  sorry                     a placeholder for a missing proof; Lean       normal keys
                            shows a warning
  #check  #eval             #check shows the type of an expression;       normal keys
                            #eval calculates a value

Note on |x|: type the | key directly, with no backslash. On a German keyboard, press AltGr and
the < key. Do not type a backslash before the bar. The abbreviation backslash-bar gives ∣
(the divides symbol), not |.
-/

/-!
## Part A: Learn from the lectures

All paths start at `C:\Dev\courses\LEANCOURSE`. LeanCourse26 is this course.
LeanCourse25 is the full course of last year.
Line numbers refer to your local copy of each file.
Your local LeanCourse25 copy has some local commits. The cited lines have the same text as the
official course files. Only the line numbers are different in two files:
* Lecture4.lean: local lines 78-92 are official lines 77-91. Local lines 202-231 are official
  lines 164-193. Local lines 264-281 are official lines 241-258. Local lines 399-400 are
  official lines 375-376. Local lines 425-435 are official lines 401-411.
* Lecture7.lean: each cited line is one line earlier in the official file.

Each skill below gives the source and says what the example shows.
Then the lecture code follows. It is real Lean code, so Lean checks it.
A remark above or after each tactic line says how the goal changes.
The lecture files often end a proof with `done`. `done` changes nothing. It only checks that
no goals remain. So most `done` lines have no remark.
A remark that starts with "(adapted:" marks a change from the lecture text.
-/

/-!
### Skill: #eval and #check

From LeanCourse25 Lecture 1, lines 113-116 and 144-160.
The example shows two commands that prove nothing.
`#eval` calculates a value. `#check` shows the type of an expression.
Put the cursor on each command and read the Infoview.
-/

/- Lean is a calculator and programming language -/
#eval 2 + 3
-- The Infoview shows 5.

#eval 2 ^ 3 + 4 * 5 - 6
-- The Infoview shows 22, because 8 + 20 - 6 = 22.

/- That is not what this course is about.
We want to write proofs.

How does Lean check these proofs?

Partial answer: By giving a type to every mathematical object.

The `#check` command asks Lean to display the type of an object.
Note the colon that means "has type" or "having type".
-/

#check 1
-- The Infoview shows `1 : ℕ`. With no other information, Lean reads a number as a natural number.
-- x ↦ x²
#check fun x : ℝ ↦ x^2
-- The type is `ℝ → ℝ`: a function from ℝ to ℝ.
#check fun n : ℤ ↦ n^2
-- The type is `ℤ → ℤ`.

#check Nat.factorial
-- The Infoview shows `Nat.factorial : ℕ → ℕ`. This is the function n ↦ n!.

/-!
### Skill: Matrices, entries and transpose

From LeanCourse25 Lecture 13, line 166 and lines 273-296.
The example shows the type `Matrix`, the transpose `ᵀ`, the determinant and the trace.
It proves that the transpose of the transpose of a matrix is the matrix again.
-/

section Lecture13
-- (adapted: this section keeps the next variable line inside this skill)

-- From LeanCourse25 Lecture 13, line 166.
variable {M : Type*}
-- (adapted: line 166 also declares R and three instances; this skill needs only the type M)
-- `{M : Type*}` declares a type M. Here M is the type of the matrix entries.
-- The curly brackets mean that Lean finds M by itself.

/- Matrices are defined in Mathlib, but generally we prefer to work
abstractly with vector spaces (or modules) without choosing a basis.
Things are often easier when stated using linear maps than with matrices. -/
#check Matrix
-- `Matrix` needs three types: one for the row indices, one for the column indices,
-- and one for the entries.

open scoped Matrix
-- This line makes the notation ᵀ available. The line `open Matrix` at the top does this too.
example {m n : Type*} (M : Matrix m n M) : Mᵀᵀ = M := rfl
-- The letter M has two meanings here. In `Matrix m n M`, M is the type of the entries.
-- After the colon, M is the name of the matrix.
-- The claim: the transpose of the transpose of M is M.
-- `rfl` is the complete proof. It unfolds ᵀ two times. Then both sides are the same matrix.
-- To unfold a name means to replace the name by its definition.
-- With `:= by rfl` instead of `:= rfl`, the Infoview shows the goal `⊢ Mᵀᵀ = M` before rfl.

-- For example, we can define the determinant and trace for an linear endomorphism,
-- not just for a matrix.
section

variable {m : Type*} (A : Matrix m m M) [DecidableEq m] [Fintype m] [CommRing M]
-- This line declares a square matrix A with entries in M.
-- The square brackets give three conditions that the determinant needs.
-- `DecidableEq m`: Lean can calculate whether two indices are equal.
-- `Fintype m`: there are finitely many indices.
-- `CommRing M`: the entries form a commutative ring. In a commutative ring,
-- `+`, `-` and `*` follow the usual rules, and a * b = b * a.

#check A.det
-- The Infoview shows `A.det : M`. The determinant is an element of M, not a matrix.

#check A.trace
-- The Infoview shows `A.trace : M`. The trace is the sum of the diagonal entries.

-- (adapted: lines 291-294 about linear maps are left out)
end

end Lecture13

/-!
Mathlib facts (the lecture does not show them):
* You write a concrete matrix as `!![a, b; c, d]`.
  Mathlib describes this notation in Mathlib/LinearAlgebra/Matrix/Notation.lean, line 22.
* Indices start at 0. `A 0 0` is top-left, `A 0 1` is top-right, `A 1 0` is bottom-left,
  and `A 1 1` is bottom-right.
* `Matrix.transpose_apply` says `Aᵀ i j = A j i` (Mathlib/LinearAlgebra/Matrix/Defs.lean,
  line 182).
* `Matrix.det_fin_two_of` says that the determinant of `!![a, b; c, d]` is `a * d - b * c`
  (Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, line 818).
  `Matrix.det_fin_two` gives the same formula for any 2 × 2 matrix (line 811).
* Without `open Matrix`, Lean does not know the symbol `ᵀ`.
  `open Matrix` also lets you write `det` for `Matrix.det`.
* `#eval` cannot calculate with `ℝ`, because real numbers are not computable in Lean.
  A value is **computable** when `#eval` can calculate it.
  For `#eval`, use integer entries, for example `(10 : ℤ)`.
-/

#check !![(1 : ℝ), 2; 3, 4]
-- The type is `Matrix (Fin 2) (Fin 2) ℝ`.
#eval (!![(1 : ℤ), 2; 3, 4]) 0 1
-- Row 0 and column 1 give the top-right entry. The Infoview shows 2.
#check Matrix.transpose_apply
#check Matrix.det_fin_two_of
#check Matrix.det_fin_two

/-!
### Skill: rfl, norm_num and ring

From LeanCourse25 Lecture 2, lines 179-218, and LeanCourse25 Lecture 6, line 157.
The examples show three tactics that calculate.
`rfl` proves an equation when both sides are the same after unfolding.
`norm_num` calculates with numbers.
`ring` proves equations that follow from the rules of commutative rings.
-/

/- If we have a statement `A : Prop`,
we can try to prove `A` using *tactics*.

The easiest tactic is **`rfl`**, which shows that an
equality holds where both sides are literally the same.

You can optionally append `done` at the end of a tactic script,
which only succeeds if you have finished the proof. -/


example (a b c : ℝ) : a * b + c = a * b + c := by
  -- Goal: a * b + c = a * b + c. Both sides are the same.
  rfl
  -- No goals.
  done
  -- `done` checks that no goals remain.


example : 2 + 2 = 4 := by rfl
-- These are natural numbers. rfl calculates 2 + 2 and sees 4 = 4.
example : (2 : ℝ) + (2 : ℝ) = (4 : ℝ) := by
  -- Goal: 2 + 2 = 4 in ℝ. For real numbers, use norm_num to calculate.
  norm_num
  -- No goals.



/- A much more powerful tactic is the **`ring`** tactic,
which will prove anything that only requires the axioms of a ring.
So it can reason with `+`, `-`, `*`, and natural number exponents,
but not with other definitions. -/

lemma foo (a b : ℝ) : a * (a + b) = a^2 + a*b := by
  -- Goal: a * (a + b) = a ^ 2 + a * b
  ring
  -- ring multiplies out both sides and compares them. No goals.
  done

-- #print foo

example (a b c : ℝ) : (a * b) * c = b * (a * c) := by
  -- Goal: a * b * c = b * (a * c). Lean reads a * b * c as (a * b) * c.
  ring
  -- No goals.
  done


example (a b c : ℝ) : (a * b) * c = a * (b * c) := by
  -- Goal: a * b * c = a * (b * c). Lean reads a * b * c as (a * b) * c.
  ring
  -- No goals.
  done

-- From LeanCourse25 Lecture 6, line 157.
example : (2 : ℂ) ^ 3 + 17 = 300 / 12 := by norm_num
-- norm_num calculates both sides in ℂ: 8 + 17 = 25 and 300 / 12 = 25. No goals.

/-!
LeanCourse26 Assignment1.lean, lines 36-37, has the same `ring` example as the example
`(a * b) * c = b * (a * c)` above. `ring` has two limits. It does not use hypotheses
(Assignment1.lean, line 293). It cannot clear a denominator such as y in x / y
(LeanCourse26 Lecture2.lean, lines 133-136). For a division, use `field_simp` first.
-/

/-!
### Skill: rw

From LeanCourse25 Lecture 2, lines 222-241, LeanCourse25 Lecture 6, lines 159-163,
and LeanCourse26 Lecture 2, lines 199-205.
The examples show how `rw` uses an equation.
To **rewrite** with an equation `a = b` means to replace `a` by `b`.
`rw [h] at h2` rewrites in the hypothesis h2. `rw [← h]` uses h from right to left.
After `rw`, Lean tries `rfl` by itself.
-/

/- The **`rw`** tactic allows you to rewrite with equalities. -/

example (a b c d e : ℝ) (h : a = b + c) (h' : e = d - b) : a + e = d + c := by
  -- Goal: a + e = d + c
  rw [h, h']
  -- rw [h] replaces a by b + c. Then rw [h'] replaces e by d - b.
  -- Goal: b + c + (d - b) = d + c
  ring
  -- No goals.
  done


/- You can use `rw ... at h` to do the rewrite steps in a hypothesis. -/

example (a b c d : ℝ) (h : a = b + c) (h' : b = 0) : a + d = d + c + b := by
  -- Goal: a + d = d + c + b
  rw [h, h']
  -- rw [h] gives b + c + d = d + c + b. Then rw [h'] replaces every b by 0.
  -- Goal: 0 + c + d = d + c + 0
  ring
  -- No goals.
  done

example (a b c d : ℝ) (h : a = b + c) (h' : b = 0) : a + d = d + c + b := by
  rw [h'] at h ⊢
  -- `at h ⊢` means: in h and in the goal. Now h : a = 0 + c.
  -- Goal: a + d = d + c + 0
  rw [h]
  -- Goal: 0 + c + d = d + c + 0
  ring
  -- No goals.
  done

-- From LeanCourse25 Lecture 6, lines 159-163.
example (x : ℝ) : x + 5 + 3 = x + 8 := by
  -- Goal: x + 5 + 3 = x + 8. Lean reads x + 5 + 3 as (x + 5) + 3.
  rw [add_assoc]
  -- The lemma add_assoc says a + b + c = a + (b + c). Goal: x + (5 + 3) = x + 8
  norm_num
  -- norm_num calculates 5 + 3 = 8. No goals.
  -- ring
  done

-- From LeanCourse26 Lecture 2, lines 199-205.
/- You can use `rw [← h]` to rewrite backwards. -/

example (a b c : ℝ) (h : a + 1 = b) (h' : a + b = c) :
    c * 2 = a * 4 + 2 := by
  -- Goal: c * 2 = a * 4 + 2
  rw [← h', ← h]
  -- rw [← h'] replaces c by a + b. Then rw [← h] replaces b by a + 1.
  -- Goal: (a + (a + 1)) * 2 = a * 4 + 2
  -- rw [← h] at h'
  ring
  -- No goals.

/-!
### Skill: ext

From LeanCourse25 Lecture 4, lines 202-231.
The examples prove that two functions are equal.
`ext x` changes the goal `f = g` into `f x = g x` for a new variable x.

For matrices: in Lean, a matrix is a function of two indices.
Mathlib marks `Matrix.ext` for the `ext` tactic (Mathlib/LinearAlgebra/Matrix/Defs.lean,
lines 72-74). So for two matrices, `ext i j` changes the goal `A = B` into `A i j = B i j`,
with new variables i and j. Drill 11 trains this.
-/

/- ## Proving two functions are equal

To prove that two functions `f g : α → β` are equal, you can prove that they are equal at every
point, using the `ext` tactic. `ext x` can prove that `f = g` if `f x = g x` for a new variable `x`.

-/

example {α β : Type*} {f g : α → β} (h : ∀ x, f x = g x): f = g := by
  -- Goal: f = g. The hypothesis h says that f x = g x for every x.
  ext y
  -- New variable y : α. Goal: f y = g y
  apply h y
  -- h y is a proof of f y = g y. No goals.

-- `rfl` can prove an equality `f = f`,
example : (fun n ↦ n + 2 : ℤ → ℤ) = (fun n ↦ n + 2 : ℤ → ℤ) := rfl
-- Both sides are the same function. So rfl is the complete proof.

-- but once two functions are not "obviously" equal, you need `ext` to prove it.
example : (fun n ↦ n + 2 : ℤ → ℤ) = (fun n ↦ n + 2 + 0 : ℤ → ℤ) := by
  -- rfl does not work
  ext n
  -- New variable n : ℤ. Goal: n + 2 = n + 2 + 0
  ring
  -- No goals.
  done

example : (fun n ↦ 2 * n : ℤ → ℤ) = (fun n ↦ n + n) := by
  -- Goal: (fun n ↦ 2 * n) = fun n ↦ n + n
  ext k
  -- New variable k : ℤ. Goal: 2 * k = k + k
  ring
  -- No goals.
  done

example : (fun (n : ℤ) ↦ 2 * n + 5) = (fun (n : ℤ) ↦ (n + 2) + (n + 6) - 3) := by
  ext k
  -- Goal: 2 * k + 5 = k + 2 + (k + 6) - 3
  ring
  -- No goals.
  done

/-!
### Skill: fin_cases

From LeanCourse25 Lecture 4, lines 264-281.
The example proves that two functions on `ZMod 7` are equal.
`ZMod 7` is the type of the integers modulo 7. It has the 7 elements 0, 1, ..., 6.
`fin_cases k` makes one goal for each value of k.

An index `i : Fin 2` has two values, 0 and 1. So `fin_cases i` makes 2 goals.
The Infoview can show a value as `⟨0, ⋯⟩` instead of `0`. This is the same element of `Fin 2`.
`simp` usually turns it back into `0`.
Drill 4 trains `fin_cases` on one index. Drill 11 trains it on two indices.
-/

/-
We have seen two new tactics:
* if there are only finitely many values for `x` (because `x` has a type which has only finitely
  many elements), `fin_cases x` does a case analysis accordingly to the value of `x`
* the `simp` tactic is used to **simplify** expressions: in the setting above, this suffices to
  prove the goal. We will revisit this later.

* One more convenient shorthand: writing `<;>` between two tactics tells Lean
  "apply the following tactic to all goals at once"
-/

-- Let's do another such example.
-- Lean figures out the co-domain of the left hand side, and the type of the function
-- on the right hand side automatically.
example : (fun x ↦ x ^ 7 + 2 * x ^ 13 : ZMod 7 → _) = (fun x ↦ 3 * x) := by
  -- Goal: (fun x ↦ x ^ 7 + 2 * x ^ 13) = fun x ↦ 3 * x
  ext k
  -- New variable k : ZMod 7. Goal: k ^ 7 + 2 * k ^ 13 = 3 * k
  fin_cases k <;> rfl
  -- fin_cases k makes 7 goals. In each goal, one of the numbers 0, 1, ..., 6 replaces k.
  -- <;> rfl runs rfl on all 7 goals. Each goal has only numbers, so rfl calculates both sides.
  -- No goals.
  done

/-!
### Skill: Sums and the entries of a product

From LeanCourse25 Lecture 6, lines 353-371.
The examples show the notation for a finite sum and two lemmas about sums.
Each proof is a lemma applied to the function f (and to n). The goal is exactly the statement
of that lemma for f. So no tactic is necessary.
-/

section Lecture6Sums
-- (adapted: this section keeps the next open line inside this skill)

open Finset
-- `open Finset` lets you write `range` instead of `Finset.range`.

/- We can use `∑ i ∈ range n, f i` to take the sum `f 0 + f 1 + ⋯ + f (n - 1)`. -/

#eval ∑ i ∈ range 11, i ^ 2
-- #eval calculates 0 ^ 2 + 1 ^ 2 + ... + 10 ^ 2. The Infoview shows 385.

example (f : ℕ → ℝ) : ∑ i ∈ range 0, f i = 0 :=
  sum_range_zero f
-- A sum with no terms is 0. The lemma sum_range_zero, applied to f, is the complete proof.

example (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n + 1), f i = (∑ i ∈ range n, f i) + f n :=
  sum_range_succ f n
-- The sum up to n + 1 is the sum up to n, plus f n. The lemma sum_range_succ, applied to f
-- and n, proves it.

/-
Here `range n` or `Finset.range n` is the set `{0, ..., n - 1}`.
Its type is `Finset ℕ`, which is a finite set of natural numbers
(We will talk more about finite sets in a later lecture.)
-/

#check Finset.range

end Lecture6Sums

/-!
Mathlib facts (the lecture does not show them):
* `∑ j, g j` without `∈` means the sum over all j of the type. For `j : Fin 2` it has two terms.
* `Matrix.mul_apply` says `(M * N) i k = ∑ j, M i j * N j k`
  (Mathlib/Data/Matrix/Mul.lean, lines 306-308).
* `Fin.sum_univ_two` says `∑ i, f i = f 0 + f 1` for a function on `Fin 2`.
  `Fin.sum_univ_three` says `∑ i, f i = f 0 + f 1 + f 2` for a function on `Fin 3`.
  Mathlib makes them from `Fin.prod_univ_two` and `Fin.prod_univ_three`
  (Mathlib/Algebra/BigOperators/Fin.lean, lines 110-121). Drill 5 trains `Fin.sum_univ_three`.
* Blueprint node M9 names four lemmas for 2 × 2 matrices: `Matrix.eta_fin_two`,
  `Matrix.mul_fin_two`, `Matrix.det_fin_two` and `Fin.sum_univ_two`.
  `Matrix.eta_fin_two` says `A = !![A 0 0, A 0 1; A 1 0, A 1 1]`
  (Mathlib/LinearAlgebra/Matrix/Notation.lean, line 468). `Matrix.mul_fin_two` writes the
  product of two matrix literals as one matrix literal (same file, line 479).
  Read each statement with `#check`.
-/

#check Matrix.mul_apply
#check Fin.sum_univ_two
#check Fin.sum_univ_three
#check Matrix.eta_fin_two
#check Matrix.mul_fin_two

/-!
### Skill: simp with a list of lemmas

From LeanCourse25 Lecture 6, lines 272-285, line 30 and lines 439-449.
A **simp lemma** is a lemma that the tactic `simp` uses automatically.
`simp` rewrites the goal again and again with simp lemmas, until no lemma applies.
`simp [a, b]` also uses the names a and b.
A name in the brackets can be a lemma, a hypothesis or a definition.
For a definition, `simp` unfolds it.
-/

def fac : ℕ → ℕ
  | 0     => 1
  | n + 1 => (n + 1) * fac n
-- `def` defines the factorial function with two cases:
-- fac 0 = 1, and fac (n + 1) = (n + 1) * fac n.

lemma fac_zero : fac 0 = 1 := by rfl
-- rfl unfolds fac 0 to 1.

lemma fac_succ (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by rfl
-- rfl unfolds fac (n + 1) with the second case of the definition.
lemma fac_succ' (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by simp [fac]
-- simp [fac] unfolds fac (n + 1) to (n + 1) * fac n. Then both sides are equal. No goals.

example : fac 4 = 24 := by rfl
-- rfl calculates fac 4 = 4 * 3 * 2 * 1 * 1 = 24.

#eval fac 100
-- #eval calculates fac 100 = 100!, a number with 158 digits.

-- From LeanCourse25 Lecture 6, line 30.
noncomputable section
-- Definitions with real numbers are not computable. `noncomputable section` allows them.

open Real
-- From LeanCourse25 Lecture 6, line 439. It lets you write sqrt for Real.sqrt.

def ϕ : ℝ := (1 + sqrt 5) / 2
def ψ : ℝ := (1 - sqrt 5) / 2
-- ϕ = (1 + √5) / 2 and ψ = (1 - √5) / 2.

@[simp] lemma ϕ_sub_ψ_ne_zero : ϕ - ψ ≠ 0 := by
  -- Goal: ϕ - ψ ≠ 0
  simp [ϕ, ψ, sub_eq_zero, div_left_inj',
    sub_eq_add_neg (1 : ℝ), CharZero.eq_neg_self_iff]
  -- simp unfolds ϕ and ψ. Then it uses the lemmas in the list, step by step:
  -- sub_eq_zero: a - b = 0 exactly when a = b.
  -- div_left_inj': a / c = b / c exactly when a = b, if c ≠ 0.
  -- sub_eq_add_neg (1 : ℝ): 1 - b = 1 + -b.
  -- CharZero.eq_neg_self_iff: a = -a exactly when a = 0.
  -- With its own simp lemmas, simp then closes the goal. No goals.

@[simp] lemma ϕ_sq : ϕ ^ 2 = ϕ + 1 := by
  -- Goal: ϕ ^ 2 = ϕ + 1
  simp [ϕ] -- (adapted: the lecture wrote "simp [ϕ, add_sq, div_pow]; ring".
  -- In Mathlib v4.35, simp closes the goal alone, so add_sq, div_pow and ring are not needed.)
  -- simp unfolds ϕ. Its own lemmas expand the power of the fraction.
  -- Then simp calculates with √5 and the numbers and closes the goal. No goals.

end
-- (adapted: this end closes the noncomputable section; the lecture file has no such end)

/-!
`@[simp]` makes a lemma a simp lemma for later proofs.

Use `#check` to read each lemma before you give it to `simp`.
The "Mathlib facts" boxes and the "Mathlib names" skills in Part A give lemma names from
blueprint nodes M7 and M9.
Drill 5 trains `simp` with a list of lemmas.
-/

/-!
### Skill: field_simp

From LeanCourse25 Lecture 6, lines 148-155 and 170-172.
`field_simp` clears the denominators of an equation.
It must know that each denominator is not 0.
-/

/-
Some useful tactics when dealing with numbers:
* `norm_num`: compute equalities and inequalities involving numerals
* `cutsat`: can do linear arithmetic on `ℕ` and `ℤ`.
* `positivity`: can show that something is positive/non-negative
  by using that its components are positive/non-negative.
* `field_simp` can simplify divisions.
-/
-- (adapted: in Lean 4.35, `cutsat` gives a warning. The new name of this tactic is `lia`.)

example (x y : ℝ) (hy : y ≠ 0) :
    2 * x / y + 1 + x * y = (2 * x + y) / y + y * x := by
  -- Hypothesis hy : y ≠ 0. Goal: 2 * x / y + 1 + x * y = (2 * x + y) / y + y * x
  field_simp
  -- field_simp uses hy and multiplies out the denominator y.
  -- Here it also closes the goal. No goals.

/-!
In many other cases, `field_simp` leaves an equation without division. Then `ring` closes it.

`field_simp` must prove that each denominator is not 0. It tries your hypotheses, `norm_num`
and `positivity` (Mathlib/Tactic/FieldSimp/Discharger.lean, lines 66-90).
If `field_simp` still keeps the division, add the fact with `have` (skill "by_contra and have").
-/

/-!
### Skill: positivity

From LeanCourse25 Lecture 6, lines 167-168.
`positivity` proves goals of the form `0 < e` or `0 ≤ e` from the form of the expression e.
-/

example (n m k : ℝ) (hn : 0 < n) (hm : 0 ≤ m) (hk : 0 < k) :
    0 < n * m + k  := by positivity
-- Goal: 0 < n * m + k. positivity looks at the parts of the expression:
-- n * m ≥ 0, because n > 0 and m ≥ 0. Also k > 0. So the sum is > 0. No goals.

/-!
`positivity` knows that even powers such as `x ^ 2` are ≥ 0.
It uses only simple hypotheses about one variable or one expression, such as `0 < x`,
`0 ≤ x` or `x ≠ 0`. It does no other reasoning.
-/

/-!
### Skill: linarith and nlinarith

From LeanCourse25 Lecture 4, lines 399-400 and 425-435.
`linarith` proves facts that follow from sums of hypotheses with constant factors.
-/

section Real
-- From LeanCourse25 Lecture 4, lines 399-400.
variable {a b c d e x y z : ℝ}

/- `linarith` can prove inequalities (and equalities)
  that follow from linear combinations of assumptions. -/

example (h₀ : a = b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  -- Hypotheses: a = b, b < c, c ≤ d and d < e. Goal: a < e
  linarith
  -- linarith combines the four hypotheses. No goals.
  done

example (x y z : ℝ) (hx : x ≤ 3 * y) (h2 : ¬ y > 2 * z)
    (h3 : x ≥ 6 * z) : x = 3 * y := by
  -- Goal: x = 3 * y. linarith reads ¬ y > 2 * z as y ≤ 2 * z.
  linarith
  -- From x ≥ 6 * z ≥ 3 * y and x ≤ 3 * y, it gets x = 3 * y. No goals.
  done

end Real
-- (adapted: the lecture file never closes this section; this end closes it here)

/-!
`linarith` works by contradiction. It adds the negation of the goal as a hypothesis.
Then it finds a sum of hypotheses with constant factors that gives a false statement,
for example 0 < 0.

The lectures show no example of `nlinarith`. LeanCourse25 Lecture21After.lean, line 452,
only names it. Mathlib describes it in Mathlib/Tactic/Linarith/Frontend.lean, lines 493-505.
First, `nlinarith` adds the fact `0 ≤ a ^ 2` for each square `a ^ 2` in the hypotheses and
the goal. Then it multiplies pairs of hypotheses, also each hypothesis with itself, and adds
the products as new facts. Finally, it runs `linarith`.
Use it when squares or products are important. Drill 9 trains it.
-/

/-!
### Skill: by_contra and have

From LeanCourse25 Lecture 4, lines 78-92, and LeanCourse26 Lecture 2, lines 286-300.
`by_contra h` starts a proof by contradiction. It adds the negation of the goal as the
hypothesis h. The new goal is `False`.
`have h : P := proof` adds the new fact h : P to the context.
`¬ P` ("not P") means `P → False`.
-/

/- ## Logic (concluded): classical reasoning

We can use classical reasoning (with the law of the excluded middle)
using the following tactics.

* `by_contra h` start a proof by contradiction.
* `by_cases h : p` to start a proof by cases on statement `p`.
* `push_neg` to push negations inside quantifiers and connectives.
-/
example (p q : Prop) (h : ¬q → ¬p) : p → q := by
  -- p and q are statements. Goal: p → q
  intro hp
  -- intro takes the assumption p as the new hypothesis hp : p. Goal: q
  by_contra h'
  -- New hypothesis h' : ¬q. Goal: False
  have := h h'
  -- have adds a new fact. h h' applies h to h'. New hypothesis this : ¬p
  apply h h' hp
  -- h h' : ¬p, and ¬p applied to hp : p gives False. No goals.
  done

-- From LeanCourse26 Lecture 2, lines 286-300.
/-
**Forwards Reasoning** is reasoning forwards from the hypotheses
that other facts must hold.
We can do this with the `have` tactic.
`intro` is used to introduce assumptions.
`exact` or `assumption` can be used to finish the proof.
-/

example (p q r : Prop) (hpq : p → q) (hpqr : p → (q → r)) : p → r := by
  intro hp
  -- New hypothesis hp : p. Goal: r
  have hq : q := hpq hp
  -- New hypothesis hq : q. Its proof is hpq applied to hp.
  have hqr : q → r := hpqr hp -- (unnecessary)
  -- New hypothesis hqr : q → r.
  have hr : r := hpqr hp hq
  -- New hypothesis hr : r.
  -- exact hr
  assumption
  -- assumption finds a hypothesis that is exactly the goal, here hr. No goals.

/-!
### Skill: constructor

From LeanCourse25 Lecture 3, lines 98-102 and 132-155.
`constructor` splits a goal `P ↔ Q` or `P ∧ Q` into two goals.
`obtain ⟨hP, hQ⟩ := h` takes a hypothesis `h : P ∧ Q` apart.
-/

example {p q : Prop} (h1 : p → q) (h2 : q → p) : p ↔ q := by
  -- Goal: p ↔ q
  constructor
  -- Two goals: p → q and q → p.
  · assumption
    -- The bullet works on the first goal only. h1 is exactly p → q.
  · exact h2
    -- exact h2 closes the second goal. No goals.
  done

/- ## Conjunction

In Lean the conjunction of two statements `P` and `Q` is denoted by `P ∧ Q`, read as "P and Q".

We can use a conjunction as follows:
* If `h : P ∧ Q` then `h.1 : P` and `h.2 : Q`.
* To prove `P ∧ Q` use the `constructor` tactic.
Note that this is the same as for `↔`.

Furthermore, we can decompose conjunction and equivalences.
* If `h : P ∧ Q`, the tactic `obtain ⟨hP, hQ⟩ := h`
  gives two new assumptions `hP : P` and `hQ : Q`.
* If `h : P ↔ Q`, the tactic `obtain ⟨hPQ, hQP⟩ := h`
  gives two new assumptions `hPQ : P → Q` and `hQP : Q → P`.
-/

example (p q r s : Prop) (h : p → r) (h' : q → s) : p ∧ q → r ∧ s := by
  intro hpq
  -- New hypothesis hpq : p ∧ q. Goal: r ∧ s
  obtain ⟨hp, hq⟩ := hpq
  -- obtain takes hpq apart into hp : p and hq : q.
  constructor
  -- Two goals: r and s.
  · apply h hp
    -- h hp is a proof of r. The first goal is closed.
  · apply h'
    -- h' : q → s. So apply h' changes the goal s into q.
    apply hq
    -- hq : q closes the goal. No goals.
  done

/-!
### Skill: Structures and complex numbers

From LeanCourse25 Lecture 7, lines 56-84, 90-110, 141-149 and 194-201.
A **structure** is a type whose objects have named parts.
`Point` is a structure with the three coordinates x, y and z.
The examples show how `ext` proves that two points are equal, coordinate by coordinate.
The complex numbers `ℂ` form a structure of the same kind, with the two parts `re` and `im`.
-/

/-
# Structures and classes

Structures are used to build data and properties together.
For example in the structure below `Point` bundles three coordinates together.
-/

@[ext] structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
-- `@[ext]` makes the lemma Point.ext for the ext tactic.

#check Point




section

/- Given a point, we get access to its coordinates / projections. -/
variable (a : Point)
#check a.x
-- The Infoview shows `a.x : ℝ`. In the same way, `z.re : ℝ` for a complex number z.
#check a.y
#check a.z
#check Point.x a
-- `Point.x a` is the same as `a.x`.

example : a.x = Point.x a := rfl

end





/- We can prove that two points are equal using the `ext` tactic. -/

example (a b : Point) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  -- Goal: a = b
  ext
  -- Three goals: a.x = b.x, a.y = b.y and a.z = b.z.
  -- or:
  -- repeat
  --   skip
  --   assumption
  assumption
  -- hx closes the first goal.
  assumption
  -- hy closes the second goal.
  assumption
  -- hz closes the third goal. No goals.
  done

example (a b : Point) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  ext <;> assumption
  -- ext makes the three goals. <;> assumption closes each goal with the matching hypothesis.
  done

#check Point.ext
#check Point.ext_iff
-- Point.ext_iff says: a = b exactly when a.x = b.x and a.y = b.y and a.z = b.z.

-- From LeanCourse25 Lecture 7, lines 141-149.
namespace Point

/- We can define operations on points, like addition. -/

def add (a b : Point) : Point := {
  x := a.x + b.x
  y := a.y + b.y
  z := a.z + b.z
}

-- (adapted: the lecture closes this namespace at line 172 and opens it again at line 192)
-- From LeanCourse25 Lecture 7, lines 194-201.
/- We can prove properties about points. `protected` in the line below means that
even in the namespace `Point` we still have to write `Point.add_comm`
(the name is not shortened) -/

protected lemma add_comm (a b : Point) : add a b = add b a := by
  -- Goal: add a b = add b a
  ext <;> simp [Point.add, add_comm]
  -- ext makes three goals, one for each coordinate, for example (a.add b).x = (b.add a).x.
  -- The Infoview writes `Point.add a b` as `a.add b`.
  -- simp [Point.add, add_comm] unfolds add. Then the goal is a.x + b.x = b.x + a.x.
  -- The lemma add_comm (a + b = b + a) closes it. The same happens for y and z.

#check Point.add_comm

end Point
-- (adapted: this end closes the namespace here)

/-!
Mathlib facts (the lecture does not show them):
* `ℂ` is a structure of the same kind, with the two coordinates `re` and `im`
  (Mathlib/Basic/Complex/Basic.lean, lines 35-39).
* `Complex.ext_iff` says: z = w exactly when z.re = w.re and z.im = w.im.
  `Complex.ext` (line 61) is the same fact as an implication.
  An **implication** is a statement of the form "if A, then B".
* Difference to `Point`: Mathlib marks `Complex.ext` for the `ext` tactic only inside its own
  file (comment on line 60). For complex numbers, use `Complex.ext_iff` or `Complex.ext`
  instead of the `ext` tactic. Drill 10 trains `Complex.ext_iff`.
* These lemmas calculate the parts: `Complex.add_re`, `Complex.mul_re`, `Complex.mul_im`,
  `Complex.I_re` (i has real part 0) and `Complex.I_im` (i has imaginary part 1).
-/

#check Complex.ext_iff
#check Complex.ext
#check Complex.add_re
#check Complex.mul_re
#check Complex.mul_im
#check Complex.I_re
#check Complex.I_im

/-!
### Skill: Mathlib names for real numbers and diagonal matrices (W1, W2 and W3)

The lectures do not show these names. Read each statement with `#check`.
The sources of the names are different:
* `pow_eq_zero_iff` comes from the hints of W1, and `sq_abs` comes from the hints of W3.
* `Matrix.diagonal` comes from blueprint node M4.
* `Real.sq_sqrt` and `Real.sqrt_pos` come from blueprint node M7.
* `Matrix.diagonal_fin_two` comes from Mathlib directly. The blueprint does not name it.

The statements:
* `pow_eq_zero_iff` says `a ^ n = 0 ↔ a = 0` when `n ≠ 0`
  (Mathlib/Algebra/GroupWithZero/Basic.lean, line 254).
* `Matrix.diagonal d` is the square matrix with the entries of d on the diagonal and 0 at all
  other places (Mathlib/Data/Matrix/Diagonal.lean, line 50). A **diagonal matrix** is a matrix
  with 0 outside the diagonal.
* `Matrix.diagonal_fin_two` says `diagonal d = !![d 0, 0; 0, d 1]`
  (Mathlib/LinearAlgebra/Matrix/Notation.lean, line 210).
* `sq_abs` says `|a| ^ 2 = a ^ 2` (Mathlib/Algebra/Order/Ring/Abs.lean, line 81).
* `Real.sq_sqrt` says `√x ^ 2 = x` when `0 ≤ x` (Mathlib/Analysis/Real/Sqrt.lean, line 178).
* `Real.sqrt_pos` says `0 < √x` exactly when `0 < x` (same file, line 286).
-/

#check pow_eq_zero_iff
#check Matrix.diagonal
#check Matrix.diagonal_fin_two
#check sq_abs
#check Real.sq_sqrt
#check Real.sqrt_pos

/-!
### Skill: Mathlib names for the identity matrix, scalars and the inverse (W3)

The lectures do not show these names. Read each statement with `#check`.
The last five names come from blueprint node M7. The other names come from Mathlib directly.
* `1` is the identity matrix I. `Matrix.one_fin_two` says that `(1 : Matrix (Fin 2) (Fin 2) α)`
  is `!![1, 0; 0, 1]` (Mathlib/LinearAlgebra/Matrix/Notation.lean, line 434).
  Here α is the type of the entries.
* `c • A` is the matrix A with each entry multiplied by the number c. `Matrix.smul_apply` says
  `(c • A) i j = c • A i j` (Mathlib/LinearAlgebra/Matrix/Defs.lean, line 307).
  For two real numbers, `smul_eq_mul` says `c • x = c * x`
  (Mathlib/Algebra/Group/Action/Defs.lean, line 75).
* `IsUnit x` means that x has an inverse. An element with an inverse is a **unit**.
  `isUnit_iff_ne_zero` says that a real number is a unit exactly when it is not 0
  (Mathlib/Algebra/GroupWithZero/Units/Basic.lean, line 264).
* `A⁻¹` is the inverse of a square matrix A. Lean defines `A⁻¹` for every square matrix.
  `Matrix.nonsing_inv_apply_not_isUnit` says `A⁻¹ = 0` when `A.det` is not a unit
  (Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean, line 175).
* `Matrix.mul_nonsing_inv` says `A * A⁻¹ = 1` (same file, line 211).
  `Matrix.nonsing_inv_mul` says `A⁻¹ * A = 1` (line 217). Both need a proof of `IsUnit A.det`.
* `Matrix.inv_eq_right_inv` says `A⁻¹ = B` when `A * B = 1` (same file, line 464).
* `Matrix.isUnit_iff_isUnit_det` says `IsUnit A ↔ IsUnit A.det` (same file, line 127).
-/

#check Matrix.one_fin_two
#check Matrix.smul_apply
#check smul_eq_mul
#check isUnit_iff_ne_zero
#check Matrix.nonsing_inv_apply_not_isUnit
#check Matrix.mul_nonsing_inv
#check Matrix.nonsing_inv_mul
#check Matrix.inv_eq_right_inv
#check Matrix.isUnit_iff_isUnit_det

/-!
### Skill: Mathlib names for the upper half-plane (W4)

The lectures do not show these names. Read each statement with `#check`.
`UpperHalfPlane.num`, `UpperHalfPlane.denom`, `UpperHalfPlane.coe_smul`,
`UpperHalfPlane.coe_smul_of_det_pos`, `Complex.div_re` and `Complex.div_im` come from blueprint
node M9. The other names come from Mathlib directly.
* `GL (Fin 2) ℝ` is the type of invertible real 2 × 2 matrices
  (Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean, line 47).
  For `g : GL (Fin 2) ℝ`, `g 0 0` is the top-left entry of g.
* `g.det` is the determinant of g as a unit. `g.det.val` is the same determinant as a real
  number. `Matrix.GeneralLinearGroup.val_det_apply` says that `g.det.val` is the determinant
  of the matrix of g (same file, line 93).
* `UpperHalfPlane` is the upper half-plane. The symbol `ℍ` needs the line
  `open scoped UpperHalfPlane` (Mathlib/Analysis/Complex/UpperHalfPlane/Basic.lean, line 30).
* A **coercion** changes an object into an object of another type. For `z : ℍ`, the coercion
  `(z : ℂ)` is the complex number of z. The Infoview shows a coercion as `↑`.
* `UpperHalfPlane.I : ℍ` is the point i (same file, line 41). `UpperHalfPlane.coe_I` says that
  its complex number is `Complex.I` (same file, line 109).
* `g • z` is the action of g on a point z of ℍ.
  `UpperHalfPlane.num g z = g 0 0 * z + g 0 1`.
  `UpperHalfPlane.denom g z = g 1 0 * z + g 1 1`.
  (Mathlib/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean, lines 30-33.)
* `UpperHalfPlane.coe_smul` says `↑(g • z) = σ g (num g z / denom g z)` for every g
  (same file, line 189). Here σ g changes nothing when det g > 0. When det g < 0, σ g is the
  complex conjugation: it changes x + iy into x − iy.
* `UpperHalfPlane.coe_smul_of_det_pos` says `↑(g • z) = num g z / denom g z` when
  `0 < g.det.val` (same file, line 192).
* `Complex.div_re` and `Complex.div_im` give the real part and the imaginary part of a quotient
  of two complex numbers (Mathlib/Basic/Complex/Basic.lean, lines 704-707).
-/

#check Matrix.GeneralLinearGroup.val_det_apply
#check UpperHalfPlane.I
#check UpperHalfPlane.coe_I
#check UpperHalfPlane.num
#check UpperHalfPlane.denom
#check UpperHalfPlane.coe_smul
#check UpperHalfPlane.coe_smul_of_det_pos
#check Complex.div_re
#check Complex.div_im

/-!
## Part B: Drills

The drills are practice, not project nodes. Replace each `sorry` with your own tactics.
Do not copy drill code into project files. Part E has the solutions.

### Drill 1: matrix entries
Skill: Matrices, entries and transpose. This drill trains how Lean numbers rows and columns:
it starts at 0.
What to try:
1. Before you read the Infoview, write down your answers for the two `#eval` lines.
   Then compare them with the Infoview.
2. Replace `sorry` with `rfl`.
-/

#eval (!![(10 : ℤ), 20, 30; 40, 50, 60]) 0 2
#eval (!![(10 : ℤ), 20, 30; 40, 50, 60]) 1 0

example : (!![(10 : ℤ), 20, 30; 40, 50, 60]) 1 2 = 60 := by
  sorry

/-!
### Drill 2: transpose
Skill: Matrices, entries and transpose. This drill trains the transpose `ᵀ` on a 2 × 3 matrix.
What to try:
1. Write down the transpose on paper. It has 3 rows and 2 columns.
2. Find the entry of the original matrix that is entry (2, 1) of the transpose.
3. Replace `sorry` with `rfl`.
-/

#eval (!![(10 : ℤ), 20, 30; 40, 50, 60])ᵀ

example : (!![(10 : ℤ), 20, 30; 40, 50, 60])ᵀ 2 1 = 60 := by
  sorry

/-!
### Drill 3: ext
Skill: ext. This drill trains `ext` on two functions ℝ → ℝ.
What to try:
1. Use `ext x`. Read the new goal in the Infoview.
2. Close the new goal with `ring`.
-/

example : (fun x : ℝ ↦ x * (x - 3)) = (fun x : ℝ ↦ x ^ 2 - 3 * x) := by
  sorry

/-!
### Drill 4: fin_cases
Skill: fin_cases. This drill trains `fin_cases` on an index `i : Fin 3`.
Here `n % 2` is the remainder of n after division by 2.
What to try:
1. Use `fin_cases i`. Count the goals in the Infoview.
2. Close all goals at once with `<;> rfl` after `fin_cases i`.
-/

example (i : Fin 3) : (![2, 4, 6] : Fin 3 → ℕ) i % 2 = 0 := by
  sorry

/-!
### Drill 5: a sum over Fin 3
Skills: rfl, norm_num and ring; Sums and the entries of a product; simp with a list of lemmas.
This drill trains `simp` with a list of lemmas on a sum over Fin 3 with three terms.
What to try:
1. Write `#check Fin.sum_univ_three` above the example. Read the statement.
2. Use `simp` with this lemma in the brackets. Then read the goal in the Infoview.
3. Choose the next tactic for this goal. If only numbers remain, use `norm_num`.
-/

example : ∑ i, (![1, 2, 3] : Fin 3 → ℝ) i = 6 := by
  sorry

/-!
### Drill 6: ring
Skill: rfl, norm_num and ring. This drill trains `ring` on a polynomial identity.
What to try:
1. Multiply out the left side on paper.
2. Replace `sorry` with `ring`.
-/

example (x : ℝ) : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by
  sorry

/-!
### Drill 7: field_simp
Skill: field_simp. This drill trains `field_simp` with a hypothesis "denominator ≠ 0".
What to try:
1. Use `field_simp`. Then read the new goal in the Infoview. It has no division.
2. Choose the next tactic for this goal. If only `+`, `-`, `*` and powers remain, use `ring`.
-/

example (x : ℝ) (hx : x - 1 ≠ 0) : (x ^ 2 - 1) / (x - 1) = x + 1 := by
  sorry

/-!
### Drill 8: positivity
Skill: positivity. This drill trains `positivity` on a sum of even powers plus 1.
What to try:
1. Explain on paper why each term is ≥ 0 or > 0.
2. Replace `sorry` with `positivity`.
-/

example (x y : ℝ) : 0 < x ^ 2 + y ^ 4 + 1 := by
  sorry

/-!
### Drill 9: nlinarith
Skill: linarith and nlinarith. This drill trains `nlinarith` on an inequality with a square.
What to try:
1. Try `linarith` first. Read the error message.
2. Then try `nlinarith`.
-/

example (x : ℝ) (h : 2 < x) : 4 < x ^ 2 := by
  sorry

/-!
### Drill 10: complex numbers
Skills: rw; constructor; Structures and complex numbers.
This drill trains `Complex.ext_iff`: compare the real parts and the imaginary parts.
What to try:
1. Calculate the product on paper. Use i² = −1.
2. Use `rw [Complex.ext_iff]`, then `constructor`. Read the two goals.
3. Close each goal with `norm_num`.
-/

example : (1 + 2 * Complex.I) * (3 - Complex.I) = 5 + 5 * Complex.I := by
  sorry

/-!
### Drill 11: two matrices are equal
Skills: ext; fin_cases. This drill trains `ext i j` for matrices and `fin_cases` on two
indices.
What to try:
1. Use `ext i j`. Read the goal. It has the two new indices i and j.
2. Use `fin_cases i <;> fin_cases j`. Count the goals: 2 × 2 = 4.
3. Close all four goals with `<;> rfl`.
-/

example : !![(1 : ℤ), 2; 3, 4] + !![10, 20; 30, 40] = !![11, 22; 33, 44] := by
  sorry

/-!
## Part C: Your project nodes

This part has no Lean code. It repeats the blueprint data for W1-W4 in plain text.
The blueprint is the file `LeanCourse26/Projects/Iwasawa/blueprint.html`.
Part F at the end of this file has the two Lean hints of each node.
Read them one at a time, only when you are stuck.
Each list "Skills you need" follows the order of Part A. It is not the order of a proof.
Write all project code yourself in `Warmup.lean`.
Notation: (a b ; c d) is the 2 × 2 matrix with the rows (a, b) and (c, d).

### W1: The 2 × 2 Gram matrix

Target in words: Let g be the real matrix (a b ; c d). The product g·gᵀ has the entries
a² + b², ac + bd and c² + d². The entry c² + d² is positive when det g ≠ 0.
The **Gram matrix** of g is the product g·gᵀ.

Statement:
  g·gᵀ = ( a²+b²  ac+bd ; ac+bd  c²+d² ), and c² + d² > 0 when det g ≠ 0.

Name idea (you choose): gram_fin_two. Goldfeld: p. 11 (example n = 2 in the proof).

Plan in mathematics:
1. Multiply the two matrices entry by entry.
2. If c = d = 0, then det g = ad − bc = 0. So det g ≠ 0 gives (c, d) ≠ (0, 0).
3. A sum of two squares that are not both zero is positive.

Lean hints: see Part F at the end of this file. Read Hint 1 first.
Try the next step yourself before you read Hint 2.

The matrix lemmas of node M9: Matrix.eta_fin_two, Matrix.mul_fin_two, Matrix.det_fin_two,
Fin.sum_univ_two.

Skills you need:
* Part A: Matrices, entries and transpose; rfl, norm_num and ring; ext; fin_cases; Sums and the
  entries of a product; simp with a list of lemmas; positivity; linarith and nlinarith;
  by_contra and have; Mathlib names for real numbers and diagonal matrices.
* Part B: Drill 1, Drill 2, Drill 3, Drill 4, Drill 5, Drill 6, Drill 8, Drill 9 and Drill 11.

Where you write it: Warmup.lean, Step 3. Step 3 asks you to write the statement of the first
part (the matrix equation) first, with a placeholder proof. Write the second part
(c² + d² > 0) below it.

### W2: The triangular step for n = 2

Target in words: One upper unipotent matrix u = (1 t ; 0 1) makes a symmetric 2 × 2 matrix
diagonal. A matrix is **upper triangular** when all entries below the diagonal are 0.
A matrix is **upper unipotent** when it is upper triangular with 1 on the diagonal.
A matrix S is **symmetric** when Sᵀ = S. A matrix is **diagonal** when it has 0 outside the
diagonal.

Statement:
  Let S = (p q ; q r) with r > 0 and t = −q/r. Then u·S·uᵀ = diagonal(p − q²/r, r).

Name idea (you choose): triangular_step_fin_two. Goldfeld: p. 11–12.

Plan in mathematics:
1. Compute u·S·uᵀ entry by entry.
2. The off-diagonal entry is q + t·r = 0.
3. The top-left entry is p + 2tq + t²r = p − q²/r.
4. For S = g·gᵀ this entry is (det g)²/(c² + d²) > 0.

Lean hints: see Part F at the end of this file. Read Hint 1 first.
Try the next step yourself before you read Hint 2.

Skills you need:
* Part A: Matrices, entries and transpose; rfl, norm_num and ring; ext; fin_cases; Sums and the
  entries of a product; simp with a list of lemmas; field_simp; by_contra and have;
  Mathlib names for real numbers and diagonal matrices.
* Part B: Drill 1 to Drill 7, and Drill 11.

Where you write it: Warmup.lean, below your work on W1.

### W3: The Iwasawa coordinates for n = 2

Target in words: Every g in GL(2, ℝ) is (y x ; 0 1)·k·(δI) with explicit formulas for x, y
and δ. GL(2, ℝ) is the group of invertible real 2 × 2 matrices. I is the identity matrix.
A matrix k is **orthogonal** when k·kᵀ = I.

Statement:
  Let g = (a b ; c d) with det g = ad − bc ≠ 0. Put x := (ac + bd)/(c² + d²),
  y := |ad − bc|/(c² + d²) and δ := √(c² + d²). Then y > 0 and δ > 0.
  The matrix k := (y x ; 0 1)⁻¹·g/δ is orthogonal, and g = (y x ; 0 1)·k·(δI).

Name idea (you choose): iwasawa_fin_two. Goldfeld: (1.2.1), p. 8.

Plan in mathematics (here z is the matrix (y x ; 0 1)):
1. If g = z·k·δ with k orthogonal, then g·gᵀ = δ²·z·zᵀ. So g·gᵀ fixes z and δ². It fixes δ
   only up to sign, and W3 chooses δ > 0.
2. z·zᵀ = (y² + x²  x ; x  1). Compare with g·gᵀ/δ² (W1): δ² = c² + d² and
   x = (ac + bd)/(c² + d²).
3. The Lagrange identity (a² + b²)(c² + d²) − (ac + bd)² = (ad − bc)² gives
   y² = (ad − bc)²/(c² + d²)². This is the top-left entry of W2 for S = g·gᵀ, divided by
   δ² = c² + d².
4. With T := δ·z you have T·Tᵀ = g·gᵀ. So T⁻¹·g is orthogonal: this is G2 in miniature.
   (G2 is a later blueprint node, the orthogonal correction.)

Lean hints: see Part F at the end of this file. Read Hint 1 first.
Try the next step yourself before you read Hint 2.

Note from blueprint node M7: In Lean, A⁻¹ exists for every square matrix. When det A is not a
unit, Mathlib sets A⁻¹ = 0. So every rule that cancels A·A⁻¹ needs a proof that A is
invertible. A **unit** is an element with an inverse. A real number is a unit when it is not 0.

Skills you need:
* Part A: all skills of W1 and W2; Mathlib names for real numbers and diagonal matrices;
  Mathlib names for the identity matrix, scalars and the inverse (W3).
* Part B: Drill 6, Drill 7 and Drill 8.

Where you write it: Warmup.lean, below your work on W2.

### W4: The coordinates are the point g·i

Target in words: For det g > 0, the pair (x, y) from W3 is the point g·i of the upper
half-plane. This is why h² is the classical upper half-plane ℍ.
The **upper half-plane** ℍ is the set of complex numbers with positive imaginary part.
Here g·i is the action of g on ℍ.
The project space hⁿ is the set of real n × n matrices that are upper triangular, have
positive diagonal entries, and have the bottom-right entry 1 (blueprint node D3). For n = 2,
these are the matrices (y x ; 0 1) with y > 0.

Statement:
  If det g = ad − bc > 0, then g·i = (ai + b)/(ci + d) = x + i·y, with x and y from W3.

Note from the blueprint: Mathlib’s action of GL(2, ℝ) on ℍ conjugates the value when
det g < 0. With that action, g·i = x + i·y holds for every g ∈ GL(2, ℝ), but g·i is then not
(ai + b)/(ci + d).

Name idea (you choose): smul_I_eq_coords. Goldfeld: Example 1.1.3, p. 4; (1.2.2), p. 9.

Plan in mathematics:
1. Multiply numerator and denominator by the conjugate d − ci.
2. The real part is (ac + bd)/(c² + d²). The imaginary part is (ad − bc)/(c² + d²).
3. Because det g > 0, ad − bc = |ad − bc|. So the imaginary part is y.

Lean hints: see Part F at the end of this file. Read Hint 1 first.
Try the next step yourself before you read Hint 2.

Note from blueprint node M9: `UpperHalfPlane.coe_smul` gives σ g applied to
(a z + b)/(c z + d). σ g is the identity when det g > 0 and complex conjugation when
det g < 0. When det g > 0, `UpperHalfPlane.coe_smul_of_det_pos` gives num g z / denom g z
directly, with num g z = a·z + b and denom g z = c·z + d.

Skills you need:
* Part A: rfl, norm_num and ring; rw; field_simp; constructor; Structures and complex numbers;
  Mathlib names for the upper half-plane (W4).
* Part B: Drill 7 and Drill 10.

Where you write it: Warmup.lean, below your work on W3.
-/

/-!
## Part D: Common errors

  Message:  unsolved goals
  Meaning:  The proof ends, but at least one goal remains. Lean lists the open goals below
            the message.
  Action:   Put the cursor after your last tactic. Read the goal in the Infoview.
            Add the next tactic.

  Message:  No goals to be solved
  Meaning:  A tactic comes after the proof is already complete. Example: field_simp closed
            the goal, and ring comes after it.
  Action:   Delete the extra tactic.

  Message:  Try this: ring_nf, together with: The `ring` tactic failed to close the goal
  Meaning:  The two sides are not equal by the rules of +, -, * and powers. Often a division,
            a hypothesis or an uncalculated matrix entry is still in the goal.
  Action:   Clear divisions with field_simp, rewrite with the hypothesis (rw), or calculate
            the entries with simp first.

  Message:  linarith failed to find a contradiction
  Meaning:  linarith cannot get the goal from sums of the hypotheses with constant factors.
  Action:   Try nlinarith. Or add the missing fact first with have.

  Message:  failed to prove positivity/nonnegativity/nonzeroness
  Meaning:  positivity cannot see from the form of the expression that it is positive.
  Action:   Check each part: is it a square, a positive number, or an expression with a
            simple hypothesis such as 0 < x? If not, use a different argument.

  Message:  `simp` made no progress, or: `field_simp` made no progress on the goal
  Meaning:  The tactic found nothing to change in the goal.
  Action:   Check the lemma names. Check that the goal contains the left side of the lemma.
            For field_simp, check that Lean can prove "denominator ≠ 0" from your hypotheses.

  Message:  Unknown identifier `…`
  Meaning:  Lean does not know this name. Often there is a typo, or the prefix Matrix.,
            Fin. or Complex. is missing.
  Action:   Check the spelling. Test the name with #check.

  Message:  No applicable extensionality theorem found for type (Lean shows ℂ on the next line)
  Meaning:  The ext tactic has no extensionality lemma for complex numbers. An extensionality
            lemma says that two objects are equal when their parts are equal.
  Action:   Use rw [Complex.ext_iff] or apply Complex.ext.
-/

/-!
## Part E: Solutions of the drills

Open only after you tried.
-/

-- Drill 1
#eval (!![(10 : ℤ), 20, 30; 40, 50, 60]) 0 2  -- 30
#eval (!![(10 : ℤ), 20, 30; 40, 50, 60]) 1 0  -- 40

example : (!![(10 : ℤ), 20, 30; 40, 50, 60]) 1 2 = 60 := by
  -- Row 1 is the second row (40, 50, 60). Column 2 is its third entry, 60.
  rfl
  -- rfl unfolds the matrix literal and sees 60 = 60.

-- Drill 2
#eval (!![(10 : ℤ), 20, 30; 40, 50, 60])ᵀ  -- !![10, 40; 20, 50; 30, 60]

example : (!![(10 : ℤ), 20, 30; 40, 50, 60])ᵀ 2 1 = 60 := by
  -- Mᵀ i j = M j i (Matrix.transpose_apply). So entry (2, 1) of the transpose is
  -- entry (1, 2) of the matrix, which is 60.
  rfl
  -- rfl unfolds the transpose and the matrix literal.

-- Drill 3
example : (fun x : ℝ ↦ x * (x - 3)) = (fun x : ℝ ↦ x ^ 2 - 3 * x) := by
  ext x
  -- Goal: x * (x - 3) = x ^ 2 - 3 * x for one real number x.
  ring
  -- ring proves this polynomial identity.

-- Drill 4
example (i : Fin 3) : (![2, 4, 6] : Fin 3 → ℕ) i % 2 = 0 := by
  fin_cases i <;> rfl
  -- fin_cases i makes one goal for each value 0, 1, 2 of i.
  -- Each goal contains only numbers, for example 4 % 2 = 0. So rfl can calculate it.

-- Drill 5
example : ∑ i, (![1, 2, 3] : Fin 3 → ℝ) i = 6 := by
  simp [Fin.sum_univ_three]
  -- Fin.sum_univ_three writes the sum as three terms. simp also reads the entries of the
  -- vector, for example ![1, 2, 3] 1 = 2. The goal now has only numbers, for example
  -- 1 + 2 + 3 = 6. The exact form can be different.
  norm_num
  -- norm_num calculates both sides. No goals.

-- Drill 6
example (x : ℝ) : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by
  ring
  -- After you multiply out, both sides are the same polynomial.

-- Drill 7
example (x : ℝ) (hx : x - 1 ≠ 0) : (x ^ 2 - 1) / (x - 1) = x + 1 := by
  field_simp
  -- field_simp uses hx to multiply both sides by x - 1. The new goal has no division,
  -- for example x ^ 2 - 1 = (x + 1) * (x - 1). The exact form can be different.
  ring
  -- ring proves the polynomial equation.

-- Drill 8
example (x y : ℝ) : 0 < x ^ 2 + y ^ 4 + 1 := by
  positivity
  -- x ^ 2 ≥ 0 and y ^ 4 ≥ 0, because the powers are even. Also 1 > 0. So the sum is > 0.

-- Drill 9
example (x : ℝ) (h : 2 < x) : 4 < x ^ 2 := by
  nlinarith
  -- linarith fails: it treats x ^ 2 as an unknown with no link to x.
  -- nlinarith also multiplies h with itself: (x - 2) * (x - 2) > 0.
  -- Add 4 * (x - 2) > 0, and you get x ^ 2 - 4 > 0.

-- Drill 10
example : (1 + 2 * Complex.I) * (3 - Complex.I) = 5 + 5 * Complex.I := by
  rw [Complex.ext_iff]
  -- Goal: the real parts are equal, and the imaginary parts are equal.
  constructor
  -- Two goals: one for the real parts and one for the imaginary parts.
  · norm_num
    -- norm_num uses simp lemmas such as Complex.mul_re and Complex.I_re. Then it calculates.
  · norm_num
    -- The same for the imaginary parts, with Complex.mul_im and Complex.I_im.

-- Drill 11
example : !![(1 : ℤ), 2; 3, 4] + !![10, 20; 30, 40] = !![11, 22; 33, 44] := by
  ext i j
  -- New indices i j : Fin 2. Goal: the entry (i, j) of the left side is
  -- the entry (i, j) of the right side.
  fin_cases i <;> fin_cases j <;> rfl
  -- fin_cases i makes 2 goals. fin_cases j splits each goal again. So 4 goals remain.
  -- In each goal, rfl adds two numbers, for example 2 + 20 = 22. No goals.

/-!
## Part F: The Lean hints of your project nodes

Read these hints only when you are stuck on a project node.
Read Hint 1 first. Try the next step yourself. Read Hint 2 only if you are still stuck.
The hints come from the blueprint. They name Mathlib lemmas and tactics. They are not proofs.

### W1: The 2 × 2 Gram matrix

Hint 1: Turn the matrix equation into entry equations. The `ext` tactic gives one goal with
arbitrary indices i j : Fin 2. Split i and j into their cases (the `fin_cases` tactic) to get four
concrete goals. Then use the 2 × 2 lemmas of M9 and calculate with `ring`.

Hint 2: For c² + d² > 0, argue by contradiction: from c² + d² = 0 get c = 0 and d = 0 (squares are ≥
0; `nlinarith` or `pow_eq_zero_iff` can help), then compute det g = 0.

### W2: The triangular step for n = 2

Hint 1: Write the claim as four entry equations. The denominator r is not 0, so you can clear it.

Hint 2: `field_simp` needs the fact r ≠ 0 as a hypothesis in the context. After it, `ring` closes
the polynomial identity.

### W3: The Iwasawa coordinates for n = 2

Hint 1: Prove the scalar identities first, as separate lemmas about real numbers. The Lagrange
identity is one `ring` call.

Hint 2: For k·kᵀ = I, check the four entries. Clear the denominators c² + d² and |ad − bc|. Use |u|²
= u² (`sq_abs`) and (√(c² + d²))² = c² + d² (`Real.sq_sqrt`).

### W4: The coordinates are the point g·i

Hint 1: For det g > 0, use Mathlib’s formula for the action of a matrix with positive determinant
(`UpperHalfPlane.coe_smul_of_det_pos`). The general `UpperHalfPlane.coe_smul` puts a conjugation σ g
around the quotient. Then compare real and imaginary parts (`Complex.ext_iff`).

Hint 2: For a quotient of complex numbers, `Complex.div_re` and `Complex.div_im` give the real and
imaginary parts.

-/
end Guide01
