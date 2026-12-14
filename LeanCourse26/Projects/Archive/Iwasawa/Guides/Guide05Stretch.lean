-- Guide 05: Stretch goals: subgroups, quotients and actions (Q1-Q3)
-- AI-written study guide (Claude Code, 2026-10-21). It contains worked examples from the
-- LeanCourse lectures, drills and their solutions. It contains no Lean statement or proof of a
-- project node. Han writes all project code in the project files.
import Mathlib

open Function (Bijective)

namespace Guide05

/-! # Guide 05: Stretch goals: subgroups, quotients and actions (Q1-Q3)

Course policy (LeanCourse26 syllabus, page 2): AI may explain Lean concepts and tactics and
give hints. The project work that you hand in must be written by you. Han writes all project
code.

## How to use this file

1. Read this file from top to bottom.
2. Put the cursor on a line of code. Then read the Infoview. The Infoview is the panel at the
   right side of VS Code. It shows the hypotheses and the goal at the cursor.
3. In Part B, replace each `sorry` with your own proof. You can work in this file. Or copy one
   drill, with its `sorry` and never with a solution, into
   LeanCourse26/Projects/Iwasawa/Playground.lean. Read the Infoview after each tactic.
4. Compare your proof with Part E only after you tried.
5. Read Part C before you start the project nodes Q1, Q2 and Q3.

CAUTION: This file is for practice only. Do not hand it in. Do not copy code from this file
into a file for project nodes (Warmup.lean or your result file). Playground.lean is for drills
only. For a project node, write each line yourself.

## What you can do after this guide

- Build a term of a structure with `where`. For example, build a subgroup from its set and its
  three closure proofs.
- Prove that two cosets are equal with `QuotientGroup.eq`.
- Turn a bijective function into an equivalence with `Equiv.ofBijective`.
- Use a set as a type (a subtype). Name the element and the proof in a term of a subtype.
- Read the types of `MulAction.compHom` and `Equiv.mulAction`. Name their inputs and their
  outputs.
- Start the stretch nodes Q1, Q2 and Q3 with a clear plan in mathematics.
-/

/-! ## Words and symbols

A term is a Lean expression, for example a number, a function or a proof.
A tactic is a command after `by`. It changes the goal.
The goal is the statement that you must prove. In the Infoview, it comes after the sign ⊢.
A hypothesis is a fact that you can use. The Infoview lists the hypotheses above the goal.

  Lean             | Meaning                                                | How to type it
  -----------------+--------------------------------------------------------+-----------------
  structure        | A type that bundles named parts. Each part is a        | Type the word.
                   | field.                                                 |
  where            | Starts the list of fields when you build a term of a   | Type the word.
                   | structure.                                             |
  :=               | Gives a field or a definition its value.               | ":" and then "="
  (x : α)          | An explicit input. You write it yourself. It is in     | ( and )
                   | round brackets.                                        |
  (e : T)          | Inside a term: a type ascription. Lean reads e as a    | ( and )
                   | term of type T, for example (1 : G) or (x : ℝ).        |
  {x : α}          | An implicit input. Lean finds its value by itself. It  | { and }
                   | is in curly brackets.                                  |
  _                | A placeholder. Lean finds the value by itself.         | _
  [MulAction M α]  | An input in square brackets. Lean finds it by itself   | [ and ]
                   | in its database of instances. This search is instance  |
                   | search. An instance is a term of a class.              |
  class            | A structure that Lean finds by instance search.        | Type the word.
  instance         | Adds a term of a class to the database of instances.   | Type the word.
  abbrev           | Starts a definition that Lean unfolds easily.          | Type the word.
  def              | Gives a name to a definition.                          | Type the word.
  lemma, theorem   | A named statement with its proof. The two words mean   | Type the word.
                   | the same.                                              |
  example          | A statement with its proof, but without a name. No     | Type the word.
                   | later proof can use it.                                |
  Prop             | The type of statements. A proof of a statement is a    | Type the word.
                   | term of that statement.                                |
  Type*            | Any type. Lean also chooses the size level of the      | Type*
                   | type (its universe) for you.                           |
  Type _           | Some type. Lean finds its universe by itself.          | Type _
  variable         | Declares inputs once. Each later declaration in the    | Type the word.
                   | same section can use them.                             |
  section, end     | A section groups lines. A `variable` line or an `open` | Type the words.
                   | line inside a section stops at its `end`.              |
  namespace        | Puts a name prefix in front of each new name. In this  | Type the word.
                   | file, each new name gets the prefix Guide05.           |
  open Function    | Opens the namespace Function. A namespace is a name    | Type the words.
                   | prefix. After this line, Bijective means               |
                   | Function.Bijective. This file opens only this one      |
                   | name with the line open Function (Bijective).          |
  @[ext]           | An attribute: an extra instruction for the next        | @[ext]
  @[to_additive]   | definition. @[ext] makes an ext lemma: two terms with  |
                   | equal fields are equal. @[to_additive] also makes the  |
                   | additive version (+ instead of *).                     |
  -- ...           | A comment. Lean ignores the rest of the line.          | --
  doc comment      | A comment that describes the next definition. It       | slash, 2 dashes
                   | starts with a slash and two dashes. It ends with a     |
                   | dash and a slash.                                      |
  #check           | Shows the type of a name in the Infoview.              | Type the word.
  #synth           | Asks Lean to find an instance by instance search. It   | Type the word.
                   | shows the result.                                      |
  x ∈ H            | x is an element of H.                                  | \in
  x⁻¹              | The inverse of x in a group.                           | \inv or \-1
  ⊥, ⊤             | The smallest subgroup {1} and the largest subgroup     | \bot, \top
                   | (the whole group).                                     |
  G ⧸ H            | The type of left cosets g·H. Lean calls it a quotient. | \quot or \/
  ↑g               | A coercion: Lean moves g into another type. Here ↑g is | Lean writes it.
                   | the coset g·H.                                         | If needed: \u
  {x : α // p x}   | A subtype: the type of the pairs ⟨x, hx⟩ of an x : α   | { and // and }
                   | and a proof hx : p x.                                  |
  ↥s               | The set s, seen as a type: the subtype {x // x ∈ s}.   | Lean writes it.
  x.1, x.2         | For a term x of a subtype: its element and its proof.  | Type the dot.
  α ≃ β            | An equivalence: a bijection from α to β together with  | \equiv or \simeq
                   | its inverse.                                           |
  Equiv.Perm X     | The type X ≃ X. Its terms are the permutations of X.   | Type the words.
  M ≃ₗ[R] N        | A linear equivalence: a bijective R-linear map. It     | \simeq \_l [R]
                   | occurs only in one lecture example.                    |
  N →* M           | A monoid homomorphism: a map that keeps * and 1. A     | \to then *
                   | monoid is a type with an associative * and a unit 1.   |
                   | Every group is a monoid.                               |
  R →+* S          | A ring homomorphism: a map that keeps +, *, 0 and 1.   | \to then +*
  M →ₗ[R] N        | An R-linear map: a map that keeps + and the            | \to \_l [R]
                   | multiplication by numbers r ∈ R. It occurs only in     |
                   | one lecture example.                                   |
  g • x            | The action of g on x. Lean calls it scalar             | \smul
                   | multiplication (smul).                                 |
  Group, CommGroup | A group. A CommGroup is a group with a * b = b * a.    | Type the words.
  CommRing,        | A commutative ring, an additive group with commutative | Type the words.
  AddCommGroup,    | + and a module M over R (an additive group with a      |
  Module R M       | scalar multiplication by R). They occur only in one    |
                   | lecture example.                                       |
  ℕ, ℤ, ℝ          | The natural numbers, the integers and the real         | \N, \Z, \R
                   | numbers.                                               |
  ZMod n           | The integers modulo n.                                 | Type the word.
  Bool, !b         | Bool is the type with the two values true and false.   | Type the word.
                   | !b means "not b".                                      | Type !
  if c then x      | The value x when c is true, else y. For b : Bool, the  | Type the words.
  else y           | Infoview shows the condition as b = true.              |
  Fin n            | The type of the n numbers 0, 1, ..., n - 1.            | Type the word.
  →                | "implies" between two statements. The function arrow   | \to
                   | between two types.                                     |
  ↔                | If and only if.                                        | \iff
  ∧                | And.                                                   | \and
  ∃                | There exists.                                          | \ex
  ∘                | Composition of functions: (g ∘ f) x = g (f x).         | \comp
  ⟨x, hx⟩          | Angle brackets build or take apart a pair, an          | \< and \>
                   | ∃-statement or a term of a subtype.                    |
  ↦                | "maps to" in fun x ↦ .... You can also write =>.       | \mapsto
  ←                | In rw [← h]: use the equation h from right to left.    | \l or \<-
  ⊢                | In the Infoview, the goal comes after this sign.       | not needed
  ·                | Starts the proof of one goal.                          | \.
  ;                | Runs two tactics one after the other on one line.      | ;
  <;>              | Runs the next tactic on every goal that the previous   | < ; >
                   | tactic made.                                           |
  noncomputable    | Tells Lean not to make runnable code for a definition. | Type the word.
  sorry            | A placeholder for a missing proof. Lean accepts it     | Type the word.
                   | with a warning.                                        |
  ᵀ                | The transpose of a matrix. It occurs in the node       | \^T
                   | texts.                                                 |

Tactics in this file:

  Tactic               | What it does to the goal
  ---------------------+---------------------------------------------------------------------
  intro x              | The goal is ∀ x, ... or P → Q. intro gives a name to the new
                       | variable or to the new hypothesis. The goal becomes the rest.
  exact t              | Closes the goal with the term t. The type of t must be the goal.
  apply t              | Uses t backwards. If t proves P → Q and the goal is Q, then the new
                       | goal is P.
  rw [h]               | h is an equation a = b or a statement P ↔ Q. rw replaces a by b
                       | (or P by Q) in the goal. Then it tries rfl.
  rw [← h]             | The same, from right to left.
  simp                 | Simplifies the goal with many Mathlib lemmas.
  simp [h]             | The same as simp. It also uses the lemma h.
  simp only [h] at *   | Simplifies only with h, in the goal and in all hypotheses.
  simp_all             | Simplifies the goal and all hypotheses together.
  constructor          | Splits a goal P ∧ Q or P ↔ Q into two goals.
  obtain ⟨x, hx⟩ := h  | Takes apart a hypothesis h : ∃ x, P x or h : P ∧ Q.
  use a                | Proves a goal ∃ x, P x with the value a. The goal becomes P a.
  cases b              | Makes one goal for each possible form of b. For b : Bool, the
                       | forms are false and true.
  fin_cases k          | Makes one goal for each value of k in a finite type.
  ext                  | Proves that two functions are equal, or two terms of a structure
                       | with @[ext]. The goal becomes: equal at each point, or equal in
                       | each field.
  assumption           | Closes the goal with a hypothesis that has the same type.
  linarith             | Proves a linear equation or inequality from the hypotheses.
  rfl                  | Closes a goal a = a or P ↔ P. The two sides must be equal by
                       | definition or by calculation.
  infer_instance       | Closes a goal such as Group (G ⧸ H) by instance search.
  trivial              | As a term: a proof of the statement True.
  exact?               | Searches Mathlib for one lemma that closes the goal.
  done                 | Checks that no goal remains. It changes nothing.
-/

/-! ## Part A: Learn from the lectures

"LC25" means the previous course LeanCourse25. "LC26" means the current course LeanCourse26.
"From LeanCourse25 Lecture 7, lines 333-341" means lines 333 to 341 of the file
../LeanCourse25/LeanCourse25/Lectures/Lecture7.lean.
All paths start in the LeanCourse26 folder. This is the folder that contains lakefile.toml.

The code in Part A is copied from the lecture files. A line "-- (adapted: ...)" marks each
change. Comment lines that start with "-- From", "-- (adapted", "-- Goal:" or "-- Note:" are
remarks of this guide. A long remark continues on the next comment lines. A "-- From" remark
has only one line. A "-- Goal:" line tells you how the goal changes. All other comment lines
inside the code of Part A come from the lecture. Each lecture comment comes directly after a
"-- From" line or after a line of code.

The lecture files start with `noncomputable section`. Part A does the same in the next line.
Then Lean makes no runnable code where it cannot make it.
-/

noncomputable section PartA

/-! ### Skill: Build a structure with where

Source: From LeanCourse25 Lecture 7, lines 63-66, 117-120 and 333-358.

What the examples show:
- `structure` makes a new type. A term of this type bundles named fields.
- `where` builds a term of a structure. Each line gives one field its value with `:=`.
- A data field gets a value. A proof field gets a proof, usually `by` and tactics.
- You must give every field that has no default value. If such a field is missing, Lean shows
  an error.
- Some fields have a default proof. For example, `Equiv` tries `rfl` for `left_inv` and
  `right_inv`. In Drill 1 this default fails, so you give the proofs yourself.
- Tip from LC25 Lecture 7, lines 112-115: write `_` as the value. A lightbulb icon then
  appears. Click it. Then Lean writes a list of all fields for you.
-/

section Lecture7

-- From LeanCourse25 Lecture 7, lines 63-66.
-- Note: `Point` is a new type. A term of `Point` has three real fields x, y and z.
-- Note: `@[ext]` makes the lemma `Point.ext`. The tactic `ext` uses it.
-- Note: see the Skill: Case analysis on a finite type.
@[ext] structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

-- From LeanCourse25 Lecture 7, lines 117-120.
-- Note: `where` opens the list of fields. Each data field gets a number.
def myPoint1 : Point where
  x := 1
  y := 2
  z := 3

-- From LeanCourse25 Lecture 7, lines 333-341.
-- Note: this structure has data fields (G, add, zero, neg) and proof fields (comm, assoc,
-- add_zero, add_neg). A proof field is a statement about the data fields.
structure AbelianGroup where
  G : Type*
  add (x : G) (y : G) : G
  comm (x y : G) : add x y = add y x
  assoc (x y z : G) : add (add x y) z = add x (add y z)
  zero : G
  add_zero : ∀ x : G, add x zero = x
  neg (x : G) : G
  add_neg : ∀ x : G, add x (neg x) = zero

-- From LeanCourse25 Lecture 7, lines 343-354.
def IntGroup : AbelianGroup where
  -- Note: the data field G gets the value ℤ.
  G := ℤ
  -- Note: the data field add gets the function with the inputs a and b and the output a + b.
  add a b := a + b
  -- `simp [foo, bar]` runs the simp tactic, but tells it to
  -- also try to simplify using lemmas `foo` and `bar`.
  -- This is the same syntax as for `rw`.
  -- Goal: before: ∀ (x y : ℤ), x + y = y + x. After `simp [add_comm]`: no goals.
  comm := by simp [add_comm]
  -- Goal: before: ∀ (x y z : ℤ), x + y + z = x + (y + z).
  -- Goal: after `intro a b c`: a + b + c = a + (b + c), with the new names a, b and c.
  -- Goal: `rw [add_assoc]` makes the two sides equal. Then `rw` closes the goal with `rfl`.
  assoc := by intro a b c; rw [add_assoc] -- `simp [add_assoc]` also works
  zero := 0
  -- Goal: before: ∀ (x : ℤ), x + 0 = x. After `simp`: no goals.
  add_zero := by simp
  neg a := -a
  -- Goal: before: ∀ (x : ℤ), x + -x = 0. After `simp`: no goals.
  add_neg := by simp

-- From LeanCourse25 Lecture 7, lines 356-358.
-- Note: this lemma uses the proof fields comm and add_zero of any term g of AbelianGroup.
lemma AbelianGroup.zero_add (g : AbelianGroup) (x : g.G) :
    g.add g.zero x = x := by
  -- Goal: before: ⊢ g.add g.zero x = x.
  -- Goal: `AbelianGroup.comm` swaps the two inputs. The goal becomes g.add x g.zero = x.
  -- Goal: `AbelianGroup.add_zero` changes g.add x g.zero into x. Then x = x closes by rfl.
  rw [AbelianGroup.comm, AbelianGroup.add_zero]

end Lecture7

/-! ### Skill: The fields of Subgroup

Source: From LeanCourse25 Lecture 11, lines 153-163, 218-219 and 226-227.

What the examples show: the first three examples use a subgroup H. A product of two members
is a member (`mul_mem`). The unit 1 is a member (`one_mem`). The inverse of a member is a
member (`inv_mem`). The last two examples show the largest subgroup ⊤ and the smallest
subgroup ⊥.

These three lemmas use a subgroup. To build a subgroup, you give four fields. The names of the
proof fields end with a prime (the sign ').

  Field     | What you give                               | Lemma that uses it later
  ----------+---------------------------------------------+------------------------------
  carrier   | The set of elements, a term of Set G.       | x ∈ H means: x is in carrier.
  mul_mem'  | A proof of                                  | mul_mem
            | a ∈ carrier → b ∈ carrier → a * b ∈ carrier |
  one_mem'  | A proof of 1 ∈ carrier.                     | one_mem
  inv_mem'  | A proof of x ∈ carrier → x⁻¹ ∈ carrier.     | inv_mem

Mathlib source of the fields:
- carrier and mul_mem': .lake/packages/mathlib/Mathlib/Algebra/Group/Subsemigroup/Defs.lean,
  lines 82 and 84.
- one_mem': .lake/packages/mathlib/Mathlib/Algebra/Group/Submonoid/Defs.lean, line 91.
- inv_mem': .lake/packages/mathlib/Mathlib/Algebra/Group/Subgroup/Defs.lean, line 299.

More facts:
- In mul_mem' and inv_mem', the elements a, b and x are implicit inputs (in curly brackets).
  The tactic `intro a b ha hb` still gives them names.
- {g | g ^ 2 = 1} is the set of all g with g ^ 2 = 1. Type the bar with the normal key of
  your keyboard. In VS Code, \| gives the divides sign ∣. That sign is wrong here
  (LC25 Lecture 7, line 48).
- Inside a where block, the Infoview can show the set as { carrier := ..., ... }.carrier.
  The tactic `simp only [Set.mem_ofPred_eq] at *` changes a ∈ {g | P g} into P a. It does
  this in the goal and in all hypotheses.
- Older files use the name Set.mem_setOf_eq. Mathlib renamed it to Set.mem_ofPred_eq
  (.lake/packages/mathlib/Mathlib/Data/Set/Operations.lean, lines 79-81).
- An additive group has the matching structure AddSubgroup. Its fields are carrier, add_mem',
  zero_mem' and neg_mem'. neg_mem' is in the same file as inv_mem', line 305. carrier and
  add_mem' come from AddSubsemigroup (Subsemigroup/Defs.lean, lines 89 and 91). zero_mem'
  comes from AddSubmonoid (Submonoid/Defs.lean, line 109).
-/

-- From LeanCourse25 Lecture 11, lines 153-156.
-- Note: the last line of this example is a lecture comment. It shows a second proof. Lean
-- ignores it.
example {G : Type*} [Group G] (H : Subgroup G) {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H := by
  -- Goal: before: hx : x ∈ H, hy : y ∈ H, ⊢ x * y ∈ H.
  -- Goal: `mul_mem hx hy` has the type x * y ∈ H. After `exact`, no goals remain.
  exact mul_mem hx hy
  --exact (Subgroup.mul_mem_cancel_right H hy).mpr hx

-- From LeanCourse25 Lecture 11, lines 158-159.
-- Note: this is a term proof. A term proof has no `by` and no tactic.
-- Note: the term `one_mem H` has exactly the type 1 ∈ H.
example {G : Type*} [Group G] (H : Subgroup G) : 1 ∈ H :=
  one_mem H

-- From LeanCourse25 Lecture 11, lines 161-163.
-- Note: a term proof. The term `inv_mem hx` has exactly the type x⁻¹ ∈ H.
example {G : Type*} [Group G] (H : Subgroup G) {x : G}
    (hx : x ∈ H) : x⁻¹ ∈ H :=
  inv_mem hx

-- From LeanCourse25 Lecture 11, lines 218-219.
-- Note: ⊤ is the whole group, seen as a subgroup. Every x is in ⊤.
-- Note: by definition, x ∈ ⊤ means the statement True. The term `trivial` proves True.
example {G : Type*} [Group G] (x : G) : x ∈ (⊤ : Subgroup G) :=
  trivial

-- From LeanCourse25 Lecture 11, lines 226-227.
-- Note: ⊥ is the smallest subgroup {1}. The lemma `Subgroup.mem_bot` says x ∈ ⊥ ↔ x = 1.
example {G : Type*} [Group G] (x : G) : x ∈ (⊥ : Subgroup G) ↔ x = 1 :=
  Subgroup.mem_bot

/-! ### Skill: Logic with ↔, ∧ and ∃

Source: From LeanCourse25 Lecture 3, lines 4, 6, 89-102, 114-126, 148-155 and 191-202.
LC26 explains the same tools in LeanCourse26/Lectures/Lecture2.lean, lines 372-379 and
431-441.

What the examples show:
- `rw` also works with a statement P ↔ Q. It replaces P by Q. `rw [← h]` replaces Q by P.
- `constructor` splits a goal P ↔ Q or a goal P ∧ Q into two goals.
- `obtain` takes apart a hypothesis P ∧ Q or ∃ x, P x.
- `use a` proves ∃ x, P x with the value a.
- Injective f means: f x = f y → x = y for all x and y. Start a proof with `intro x y hxy`.

You need these tools for cosets (QuotientGroup.eq is an ↔ statement) and for bijections.
-/

section Lecture3

-- From LeanCourse25 Lecture 3, lines 4 and 6. The examples below need them.
open Real
variable (a b c : ℝ)

-- From LeanCourse25 Lecture 3, lines 89-93.
-- Note: the lemma `exp_le_exp` (full name Real.exp_le_exp) says rexp x ≤ rexp y ↔ x ≤ y.
-- Note: the Infoview writes rexp for Real.exp, the real exponential function. The line open Real
-- turns on this short name.
example (h : exp a ≤ exp b) : a ≤ b := by
  -- Goal: before: h : rexp a ≤ rexp b, ⊢ a ≤ b.
  -- Goal: `rw [← exp_le_exp]` uses the ↔ from right to left. The goal becomes rexp a ≤ rexp b.
  rw [← exp_le_exp]
  -- Goal: `assumption` finds h. No goals remain.
  assumption
  --apply exp_le_exp.1
  done

-- From LeanCourse25 Lecture 3, lines 98-102.
example {p q : Prop} (h1 : p → q) (h2 : q → p) : p ↔ q := by
  -- Goal: before: ⊢ p ↔ q. After `constructor`: two goals, p → q and q → p.
  constructor
  -- Goal: the first goal p → q is exactly h1. `assumption` finds it.
  · assumption
  -- Goal: the second goal q → p is exactly h2. `exact h2` closes it.
  · exact h2
  done

-- From LeanCourse25 Lecture 3, line 114.
-- Note: this is the lecture's own definition for functions ℝ → ℝ. Mathlib has the general
-- version `Function.Injective`. It means the same for a function between any two types.
def Injective (f : ℝ → ℝ) : Prop := ∀ x y : ℝ, f x = f y → x = y

-- From LeanCourse25 Lecture 3, lines 117-126.
example (f g : ℝ → ℝ) (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  -- Goal: before: ⊢ Injective (g ∘ f).
  -- Goal: `intro x y hxy` unfolds Injective. Now hxy : (g ∘ f) x = (g ∘ f) y and ⊢ x = y.
  intro x y hxy
  --specialize hg (f x) (f y) hxy
  --specialize hf x y hg
  --assumption
  -- Goal: `apply hf` uses hf backwards. The goal becomes f x = f y.
  apply hf
  -- Goal: `apply hg` uses hg backwards. The goal becomes g (f x) = g (f y).
  apply hg
  -- Goal: (g ∘ f) x means g (f x). So hxy is the goal. `assumption` closes it.
  assumption
  done

-- From LeanCourse25 Lecture 3, lines 148-155.
example (p q r s : Prop) (h : p → r) (h' : q → s) : p ∧ q → r ∧ s := by
  -- Goal: before: ⊢ p ∧ q → r ∧ s. After `intro hpq`: hpq : p ∧ q, ⊢ r ∧ s.
  intro hpq
  -- Goal: `obtain` takes hpq apart into hp : p and hq : q.
  obtain ⟨hp, hq⟩ := hpq
  -- Goal: `constructor` makes two goals: r and s.
  constructor
  -- Goal: `h hp` is a proof of r. It closes the first goal.
  · apply h hp
  -- Goal: `apply h'` changes the goal s into q. Then `apply hq` closes it.
  · apply h'
    apply hq
  done

-- From LeanCourse25 Lecture 3, lines 191-193.
example (p q r s : Prop) (h : p ↔ r) (h' : q ↔ s) : p ∧ q ↔ r ∧ s := by
  -- Goal: before: ⊢ p ∧ q ↔ r ∧ s. `rw [h]` replaces p by r. `rw [h']` replaces q by s.
  -- Goal: the goal is then r ∧ s ↔ r ∧ s. `rw` closes it with `rfl`.
  rw [h, h']
  done

-- From LeanCourse25 Lecture 3, lines 195-202.
example (P : ℕ → Prop) (h : ∃ n > 42, P n) : ∃ m > 5, P m := by
  -- Goal: before: h : ∃ n > 42, P n, ⊢ ∃ m > 5, P m.
  -- Goal: `obtain` gives n, hn : n > 42 and hnP : P n.
  obtain ⟨n, hn, hnP⟩ := h
  -- Goal: `use n` chooses m := n. The goal becomes n > 5 ∧ P n.
  use n
  -- Goal: `constructor` makes two goals: n > 5 and P n.
  constructor
  -- Goal: `linarith` proves n > 5 from hn : n > 42.
  · linarith
  · -- exact hnP
    -- Goal: `assumption` finds hnP : P n.
    assumption
  done

end Lecture3

/-! ### Skill: Cosets and QuotientGroup.eq

Source: From LeanCourse25 Lecture 11, lines 284-292.

A left coset g·H is the set of all products g·h with h ∈ H.

What the examples show: G ⧸ H is the type of left cosets g·H. If H is normal, G ⧸ H is a
group, and the map g ↦ g·H is a group homomorphism.

More facts:
- A subgroup H is normal when g·h·g⁻¹ ∈ H for all g ∈ G and h ∈ H. If H is not normal,
  G ⧸ H is only a type of cosets. Lean gives it no group structure.
- The coset g·H is the term (g : G ⧸ H). The Infoview shows it as ↑g.
- QuotientGroup.eq tells you when two cosets are equal. Mathlib states it in
  .lake/packages/mathlib/Mathlib/GroupTheory/Coset/Defs.lean, line 198:

      protected theorem eq {a b : α} : (a : α ⧸ s) = b ↔ a⁻¹ * b ∈ s :=

- In words: a·s = b·s exactly when a⁻¹·b ∈ s. The word protected means that you always
  write the full name QuotientGroup.eq.
- rw also works with an ↔ statement (Skill: Logic with ↔, ∧ and ∃). So
  `rw [QuotientGroup.eq]` changes a goal ↑a = ↑b into a⁻¹ * b ∈ s.
- QuotientGroup.mk_surjective (same file, line 165) says that every coset is ↑g for some g.
-/

-- From LeanCourse25 Lecture 11, lines 284-286.
/- If `H` is an arbitrary subgroup, `G ⧸ H` is the type of left cosets
of `H`. -/
-- Note: this example is a term. It has no tactic and no goal.
example {G : Type*} [Group G] (H : Subgroup G) : Type _ := G ⧸ H

-- From LeanCourse25 Lecture 11, lines 288-289.
/- If `H` is normal, this type can be equipped with a group structure. -/
-- Goal: before `infer_instance`: ⊢ Group (G ⧸ H). It needs the assumption [H.Normal].
-- Goal: `infer_instance` finds the group structure by instance search. No goals remain.
example {G : Type*} [Group G] (H : Subgroup G) [H.Normal] : Group (G ⧸ H) := by infer_instance

-- From LeanCourse25 Lecture 11, lines 291-292.
-- Note: for a normal subgroup H, `QuotientGroup.mk' H` is the map g ↦ g·H.
-- Note: it is a group homomorphism G →* G ⧸ H.
-- Note: the Skill: Read the type of MulAction.compHom explains the arrow →*.
example {G : Type*} [Group G] (H : Subgroup G) [H.Normal] : G →* G ⧸ H :=
  QuotientGroup.mk' H

-- Note: the next two lines are not from a lecture. They show two Mathlib lemmas in the
-- Infoview. Put the cursor on each line.
#check QuotientGroup.eq
#check QuotientGroup.mk_surjective

/-! ### Skill: Case analysis on a finite type

Source: From LeanCourse25 Lecture 4, lines 276-281 of your local copy.
In the official course text, these are lines 275-280. Your local copy has one extra empty
line near the top. Also from LeanCourse25 Lecture 7, lines 104-107.

What the examples show: `fin_cases k` makes one goal for each value of k in a finite type.
`<;>` runs the next tactic on all these goals. `ext` splits an equality into smaller goals.

More facts:
- ZMod 7 is the type of the integers modulo 7. It has the 7 elements 0, 1, ..., 6.
- For b : Bool, the tactic `cases b` makes two goals. One goal has false in place of b. The
  other goal has true.
- LC25 Lecture 4, lines 271-272, explains <;> (official text: lines 270-271). LC25 Lecture 7,
  line 106, uses it.
-/

-- From LeanCourse25 Lecture 4, local lines 276-281 (official text: lines 275-280).
-- Lean figures out the co-domain of the left hand side, and the type of the function
-- on the right hand side automatically.
example : (fun x ↦ x ^ 7 + 2 * x ^ 13 : ZMod 7 → _) = (fun x ↦ 3 * x) := by
  -- Goal: before: the two functions ZMod 7 → ZMod 7 are equal.
  -- Goal: `ext k` changes the goal to k ^ 7 + 2 * k ^ 13 = 3 * k for one element k.
  ext k
  -- Goal: `fin_cases k` makes 7 goals, one for each value k = 0, 1, ..., 6.
  -- Goal: `<;> rfl` runs `rfl` on all 7 goals. `rfl` closes each goal by calculation.
  fin_cases k <;> rfl
  -- Goal: no goals remain. `done` checks this.
  done

-- From LeanCourse25 Lecture 7, lines 104-107.
-- Note: it uses the structure Point of the Skill: Build a structure with where.
example (a b : Point) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  -- Goal: before: ⊢ a = b. `ext` uses the lemma Point.ext that @[ext] made.
  -- Goal: after `ext`: three goals, a.x = b.x, a.y = b.y and a.z = b.z.
  -- Goal: `<;> assumption` closes each goal with the matching hypothesis hx, hy or hz.
  ext <;> assumption
  done

/-! ### Skill: Equiv, a bijection with its inverse

Source: From LeanCourse25 Lecture 7, lines 312-324.

What the examples show (lecture text, lines 314-316): an equivalence between two types is a
bijection with a chosen inverse. Lean writes it Equiv α β or α ≃ β.
- e.toFun x and e x apply the forward function of e to x. e x is the short form.
- e.symm is the inverse equivalence from β to α. e.symm y applies the inverse to y : β.

Mathlib defines Equiv with four fields
(.lake/packages/mathlib/Mathlib/Logic/Equiv/Defs.lean, lines 67-77):

  Field      | Meaning
  -----------+------------------------------------------
  toFun      | The function α → β.
  invFun     | The inverse function β → α.
  left_inv   | invFun (toFun x) = x for every x : α.
  right_inv  | toFun (invFun y) = y for every y : β.

You can build an equivalence with where and these four fields. Drill 1 trains this.
-/

-- From LeanCourse25 Lecture 7, line 318.
-- Note: `#check Equiv` shows the type of Equiv in the Infoview.
#check Equiv

-- From LeanCourse25 Lecture 7, lines 320-324.
-- Note: each example is a term proof. No tactic runs. The type after the last colon is the
-- goal. The term after := has this type.
example {α β : Type*} (e : α ≃ β) (x : α) : β := e.toFun x
example {α β : Type*} (e : α ≃ β) (x : α) : β := e x

example {α β : Type*} (e : α ≃ β) : β ≃ α := e.symm
example {α β : Type*} (e : α ≃ β) (y : β) : α := e.symm y

/-! ### Skill: Equiv.ofBijective

Source: From LeanCourse25 Lecture 13, lines 166, 185-187 and 249-250.

What the example shows: LinearEquiv.ofBijective f hf builds a linear equivalence M ≃ₗ[R] N
from a linear map f and a proof hf : Bijective f. Line 16 of the lecture file opens the
namespace Function. So Bijective means Function.Bijective. This guide opens the name
Bijective at its top, in the line open Function (Bijective).

More facts:
- For plain functions, Mathlib has the same tool:

      Equiv.ofBijective (f : α → β) (hf : Bijective f) : α ≃ β

  (.lake/packages/mathlib/Mathlib/Logic/Equiv/Defs.lean, line 821).
- Function.Bijective f is defined as Injective f ∧ Surjective f
  (.lake/packages/mathlib/Mathlib/Logic/Function/Defs.lean, lines 163-164).
- To prove P ∧ Q, use constructor (Skill: Logic with ↔, ∧ and ∃). It also splits
  Bijective f. The reason is that Lean unfolds the definition of Bijective.
- Injective f means: f a₁ = f a₂ → a₁ = a₂ for all a₁ and a₂. Start with intro a₁ a₂ h.
- Surjective f means: for every b there is an a with f a = b. Start with intro b. Then give a
  with use a (LC26: LeanCourse26/Lectures/Lecture1.lean, line 73) or with exact ⟨a, proof⟩.
- Equiv.ofBijective is noncomputable. Lean cannot run its inverse function. Write
  noncomputable in front of a def or an example that uses it. The LC25 lecture files write
  noncomputable section at the top instead (for example LC25 Lecture 13, line 17).
-/

section Lecture13Linear

-- From LeanCourse25 Lecture 13, line 166. The example below needs these variables.
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

-- From LeanCourse25 Lecture 13, lines 185-187.
variable {N N' : Type*}
  [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']

-- From LeanCourse25 Lecture 13, lines 249-250.
-- A linear equivalence is a linear map which is surjective and injective.
-- Note: a term proof. The term `LinearEquiv.ofBijective f hf` has the type M ≃ₗ[R] N.
example (f : M →ₗ[R] N) (hf : Bijective f) : M ≃ₗ[R] N := LinearEquiv.ofBijective f hf

end Lecture13Linear

-- Note: this line is not from a lecture. It shows the version for plain functions.
#check Equiv.ofBijective

/-! ### Skill: A set as a type (subtype)

Source: From LeanCourse25 Lecture 8, lines 179-188.

What the examples show: a subtype {x : α // p x} is a type. Its terms are pairs ⟨x, hx⟩ of an
element x : α and a proof hx : p x. A set s : Set α becomes the subtype {x // x ∈ s}. Lean
writes this type as ↥s. The step from the set to the type is a coercion.

More facts:
- For y : {x : α // p x}, y.1 (also y.val) is the element of α. y.2 (also y.property) is the
  proof of p y.1.
- ⟨x, hx⟩ builds a term of the subtype from x and hx.
- Equiv.ofBijective and Equiv.mulAction work with types. A map that starts on a set of
  matrices needs the set as a subtype.
-/

-- From LeanCourse25 Lecture 8, line 179.
#check {x : ℝ // 2 ≤ x }

-- From LeanCourse25 Lecture 8, lines 181-188.
/- You can also treat a set `s` as the subtype `{x // x ∈ s}`.
This operation is a coercion. -/
section
variable (s : Set ℝ)
#check (s : Type)

-- Note: x : s means that x is a term of the subtype ↥s. (x : ℝ) is its element x.1 in ℝ.
-- Note: the term x.2 is the proof of x.1 ∈ s. So it has exactly the type of the statement.
example (s : Set ℝ) (x : s) : (x : ℝ) ∈ s := x.2
end

/-! ### Skill: Group actions with MulAction

Source: From LeanCourse25 Lecture 13, lines 49-51.

What the examples show: the two laws of a group action.

    (g * g') • x = g • (g' • x)    (the lemma mul_smul)
    1 • x = x                      (the lemma MulAction.one_smul)

The Infoview writes g • g' • x without brackets. It means g • (g' • x).

More facts:
- MulAction G X is a class. A class is a structure that Lean finds by instance search.
- MulAction extends the class SemigroupAction. So MulAction contains all parts of
  SemigroupAction and adds more parts.
- SemigroupAction gives • and the law mul_smul
  (.lake/packages/mathlib/Mathlib/Algebra/Group/Action/Defs.lean, lines 105-107).
- MulAction adds the law one_smul (same file, lines 136-138).
- smul_smul is mul_smul read from right to left: a₁ • a₂ • b = (a₁ * a₂) • b (same file,
  line 414).
- one_smul says 1 • b = b (same file, line 419).
-/

section Lecture13Actions

-- From LeanCourse25 Lecture 13, line 49.
-- Note: G is a group. X is a type. G acts on X.
variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

-- From LeanCourse25 Lecture 13, line 50.
-- Goal: before: ⊢ (g * g') • x = g • g' • x. The term `mul_smul g g' x` has exactly this
-- type. After `exact`, no goals remain.
example (g g' : G) (x : X) : (g * g') • x = g • (g' • x) := by exact mul_smul g g' x

-- From LeanCourse25 Lecture 13, line 51.
-- Goal: before: ⊢ 1 • x = x. The term `MulAction.one_smul x` has exactly this type.
example (x : X) : (1 : G) • x = x := by exact MulAction.one_smul x

/-! ### Skill: A group acts on itself

Source: From LeanCourse25 Lecture 13, lines 64-89 and 118-120.

What the examples show: Mathlib already has an action of G on G. It is left multiplication:
g • x = g * x. You can also build an action yourself with where. Lean also knows the
diagonal action on pairs: g • (h, k) = (g • h, g • k).

More facts:
- #check Monoid.toMulAction G shows the name and the type of the found action. The Mathlib
  source defines it by left multiplication
  (.lake/packages/mathlib/Mathlib/Algebra/Group/Action/Defs.lean, lines 470-471).
- Mathlib also lets G act on the cosets G ⧸ H by left multiplication: g • (a·H) = (g·a)·H.
  This is the instance MulAction.quotient
  (.lake/packages/mathlib/Mathlib/GroupTheory/GroupAction/Quotient.lean, line 83).
- #check MulAction.quotient shows the input [MulAction.QuotientAction X H]. QuotientAction X H
  is a class (same file, line 52). It says: if a and a′ are in the same coset of H, then
  b • a and b • a′ are in the same coset of H. Then the action descends to G ⧸ H. This means:
  the rule b • (a·H) := (b • a)·H does not depend on the choice of a in its coset.
- For X = G with left multiplication, Mathlib gives this instance as
  MulAction.left_quotientAction (same file, line 67). Instance search finds it. You do not
  supply it.
- The lemma MulAction.Quotient.smul_coe (same file, line 98) states
  b • (g : G ⧸ H) = ↑(b • g).
- Lean finds this action by itself. You do not prove its laws.
-/

-- From LeanCourse25 Lecture 13, lines 64-73.
/- Let's give an example: there are at least three actions of any group on itself
(1) doing nothing: `g • x = x` for all g and x
(2) acting by multiplication: `g • x = g * x`
(3) acting by conjugation: `g • x = g * x * g⁻¹`

Mathlib has such an instance already: which one does it use?
The `#synth` command asks Lean "find this instance using typeclass search, and tell me how it is
called".
-/
#synth MulAction G G

-- From LeanCourse25 Lecture 13, lines 75-76.
-- Let's look at the definition of the action to see which one it is.
#check Monoid.toMulAction G

-- From LeanCourse25 Lecture 13, lines 78-79.
-- We can even verify this ourselves.
-- Goal: before: ⊢ g • g' = g * g'. `simp only [smul_eq_mul]` rewrites g • g' into g * g'.
-- Goal: then the two sides are equal, and simp closes the goal. No goals remain.
example {g g' : G} : g • g' = g * g' := by simp only [smul_eq_mul]

-- From LeanCourse25 Lecture 13, lines 83-89.
-- Let's add another definition, of the trivial action of G on itself.
-- (adapted: the lecture writes `instance trivialAction : MulAction G G where`. Here it is an
-- `example`, so that Lean adds no second action of G on G to its database of instances.)
-- Note: in the lecture, the word instance adds this action to the database of instances.
-- After that line, #synth MulAction G G finds the new action (lecture lines 93-94).
-- Note: a definition that is no instance, for example an abbrev, gives a term of a class. The
-- keyword instance adds such a term to the database in the same way. This guide uses example,
-- so the rest of the file keeps the Mathlib action.
-- Note: the data field smul says g • x := x. The two proof fields are the two action laws.
-- Note: Lean can warn that g is an unused variable. This is only a warning.
example : MulAction G G where
  smul g x := x
  -- Goal: before: ⊢ 1 • x = x, with the new •.
  -- Goal: `simp [(· • ·)]` unfolds • to its definition. The goal becomes x = x and closes.
  one_smul x := by
    -- simp [HSMul.hSMul] works
    simp [(· • ·)]
  -- Goal: before: the law (x * y) • b = x • y • b for all x, y and b. After the unfolding,
  -- it is b = b. simp closes it.
  mul_smul := by simp [(· • ·)]

-- From LeanCourse25 Lecture 13, lines 118-120.
-- Lean knows about the diagonal action of a group.
-- (adapted: the lecture writes `instance : MulAction G (X × X) := by infer_instance`. Here it
-- is an `example`, so that Lean adds no new instance.)
-- Goal: before: ⊢ MulAction G (X × X). `infer_instance` finds the Mathlib action on pairs.
example : MulAction G (X × X) := by infer_instance
-- Note: the two sides are equal by definition. So the term `rfl` proves the statement.
example {g h k : G} : g • (h, k) = (g • h, g • k) := rfl

-- Note: the next three lines are not from a lecture. They show the action of G on G ⧸ H.
#check MulAction.quotient
#check MulAction.Quotient.smul_coe
#check MulAction.left_quotientAction

end Lecture13Actions

/-! ### Skill: Read the type of MulAction.compHom

Source: no lecture builds compHom. So the source is Mathlib itself:
.lake/packages/mathlib/Mathlib/Algebra/Group/Action/Hom.lean, lines 41-51.
Lines 43-46 hold a doc comment. It says: a multiplicative action of M on α and a monoid
homomorphism N → M induce a multiplicative action of N on α. It also points to the Mathlib
note "reducible non-instances". The other lines are:

    variable (α)

    @[to_additive]
    abbrev compHom [Monoid N] (g : N →* M) : MulAction N α where
      smul := SMul.comp.smul g
      one_smul _ := by simpa [(· • ·)] using one_smul ..
      mul_smul _ _ _ := by simpa [(· • ·)] using mul_smul ..

Line by line:
- Line 41: variable (α) makes the type α an explicit input of the next definitions.
- Line 47: @[to_additive] also makes the additive version AddAction.compHom.
- Line 48: the abbrev compHom takes g : N →* M and returns MulAction N α. The word where
  starts its fields.
- Line 49: the new action is n • x := (g n) • x.
- Line 50: this proves the law 1 • x = x for the new action.
- Line 51: this proves the law (n * n') • x = n • n' • x for the new action.
- You do not run these lines. They are Mathlib's own proofs inside the definition. You only
  read the type, for example with #check MulAction.compHom (Drill 8).

More facts:
- Line 25 of the same file adds two hidden inputs: variable [Monoid M] [MulAction M α].
- So compHom has these inputs: the type α (explicit), an action of M on α (in square
  brackets), and g : N →* M (explicit).
- The output is an action of N on α.
- LC25 Lecture 7, lines 406-410, explains inputs in square brackets.
- The lemma MulAction.compHom_smul_def (same file, lines 60-63) states the formula
  a • x = (f a) • x.

The input g : N →* M is a monoid homomorphism. The lecture examples below show how to use
one. A group homomorphism is a monoid homomorphism between two groups (LC25 Lecture 11,
lines 107-109).
-/

-- From LeanCourse25 Lecture 11, lines 56-59.
example {M N : Type*} [Monoid M] [Monoid N] (x y : M) (f : M →* N) :
    f (x * y) = f x * f y := by
  -- Goal: before: ⊢ f (x * y) = f x * f y. The term `f.map_mul x y` has exactly this type.
  exact f.map_mul x y
  -- or: exact MonoidHom.map_mul f x y

-- From LeanCourse25 Lecture 11, lines 111-113.
-- Note: a term proof for groups. `f.map_mul x y` is short for MonoidHom.map_mul f x y.
example {G H : Type*} [Group G] [Group H] (x y : G) (f : G →* H) :
    f (x * y) = f x * f y :=
  f.map_mul x y

-- From LeanCourse25 Lecture 11, lines 115-117.
example {G H : Type*} [Group G] [Group H] (x : G) (f : G →* H) :
    f (x⁻¹) = (f x)⁻¹ := by
  -- Goal: before: ⊢ f x⁻¹ = (f x)⁻¹. The term `f.map_inv x` has exactly this type.
  exact f.map_inv x

/-! ### Skill: Read the type of Equiv.mulAction

Source: no lecture builds Equiv.mulAction. So the source is Mathlib itself:
.lake/packages/mathlib/Mathlib/Algebra/Group/Action/TransferInstance.lean, lines 27-33.
Line 28 holds a doc comment: "Transfer MulAction across an Equiv". Line 29 holds the
attribute @[to_additive] with a doc comment for the additive version Equiv.addAction.
The other lines are:

    variable (M) [Monoid M] in

    protected abbrev mulAction (e : α ≃ β) [MulAction M β] : MulAction M α where
      __ := e.smul M
      one_smul := by simp [smul_def]
      mul_smul := by simp [smul_def, mul_smul]

Line by line:
- Line 27: variable (M) [Monoid M] in makes M an explicit input and a monoid. This holds for
  the next definition only.
- Line 30: the abbrev takes e : α ≃ β and an action of M on β. It gives an action of M on α.
- Line 31: __ := e.smul M takes the new • from Equiv.smul.
- Line 32: this proves the law 1 • a = a for the new action.
- Line 33: this proves the law (m * m') • a = m • m' • a for the new action.
- You do not run these lines. They are Mathlib's own proofs. You only read the type, for
  example with #check Equiv.mulAction (Drill 9).

More facts:
- Inputs: the acting monoid M (explicit), an equivalence e : α ≃ β (explicit), and an action
  of M on β (in square brackets).
- Output: an action of M on α.
- The new action is m • a = e.symm (m • e a). You move a to β with e. You act there with m.
  Then you move back with e.symm.
- The lemma Equiv.smul_def states this formula. Mathlib makes it from Equiv.pow_def with
  to_additive (.lake/packages/mathlib/Mathlib/Algebra/Group/TransferInstance.lean,
  lines 89-92).

The lecture lines below link actions and equivalences. An action gives for each g a
permutation of X, that is a term of Equiv.Perm X, the type X ≃ X.
-/

-- From LeanCourse25 Lecture 13, lines 53-55.
-- In your algebra course, you might have seen a different definition, of a group action as a
-- group homomorphism `G → S_X` to the permutation group on `X`: Lean knows this also.
#check MulAction.toPermHom

-- From LeanCourse25 Lecture 13, lines 57-58.
-- If you want to just want to know the permutation induced by one particular element, use `toPerm`.
#check MulAction.toPerm

end PartA

/-! ## Part B: Drills

Each drill trains one skill of Part A on objects that do not occur in the project.
The drills are practice. They are not project nodes.

CAUTION: This file is for practice only. Do not hand it in. Do not copy code from this file
into a file for project nodes (Warmup.lean or your result file). Playground.lean is for drills
only.

1. Go to a drill. Read its comment.
2. Replace each `sorry` with your proof. Read the Infoview after each tactic.
3. Compare with Part E only after you tried.
-/

/-! ### Drill 1: Build a structure with where

Skill: Build a structure with where. You give every field of a structure in a where block.
You give both the data and the proofs.

What to try:
1. Put the cursor after `by` in left_inv and read the goal.
2. Name the Boolean with `intro b`. Then split it with `cases b`.
3. Close each case with `rfl`. You can join steps 2 and 3 with `<;>`.
-/

-- The map b ↦ !b is its own inverse. So it gives an equivalence Bool ≃ Bool.
example : Bool ≃ Bool where
  toFun := fun b => !b
  invFun := fun b => !b
  left_inv := by
    sorry
  right_inv := by
    sorry

/-! ### Drill 2: The fields of an additive subgroup

Skill: The fields of Subgroup. You build an AddSubgroup with the four fields carrier,
add_mem', zero_mem' and neg_mem'. Even n means that n = r + r for some r.

What to try:
1. In add_mem', name everything with `intro a b ha hb`.
2. Write `simp only [Set.mem_ofPred_eq] at *`. Then the Infoview shows Even a in place of
   a ∈ {n | Even n}.
3. Find the closure lemmas with `exact?`. This tactic searches Mathlib for a lemma that
   closes the goal. For zero_mem', try `simp`.
-/

-- The even integers form a subgroup of (ℤ, +).
example : AddSubgroup ℤ where
  carrier := {n | Even n}
  add_mem' := by
    sorry
  zero_mem' := by
    sorry
  neg_mem' := by
    sorry

/-! ### Drill 3: The fields of Subgroup

Skill: The fields of Subgroup. You build a Subgroup with the four fields carrier, mul_mem',
one_mem' and inv_mem'.

What to try:
1. In mul_mem', write `intro a b ha hb`. Then write `simp only [Set.mem_ofPred_eq] at *`.
2. Rewrite (a * b) ^ 2 with `mul_pow`. Then rewrite with `ha` and `hb`. If the goal is
   1 * 1 = 1, rewrite with `one_mul`.
3. In inv_mem', rewrite with `inv_pow`, `ha` and `inv_one`. For one_mem', try `simp`.
4. The lemmas: mul_pow says (a * b) ^ n = a ^ n * b ^ n. It needs a commutative
   multiplication. inv_pow says a⁻¹ ^ n = (a ^ n)⁻¹. inv_one says 1⁻¹ = 1. one_mul says
   1 * a = a.
-/

-- In a commutative group, the elements g with g ^ 2 = 1 form a subgroup.
example {G : Type*} [CommGroup G] : Subgroup G where
  carrier := {g | g ^ 2 = 1}
  mul_mem' := by
    sorry
  one_mem' := by
    sorry
  inv_mem' := by
    sorry

/-! ### Drill 4: QuotientGroup.eq

Skill: Cosets and QuotientGroup.eq. You change an equality of cosets into a membership with
`rw [QuotientGroup.eq]`.

What to try:
1. Write `rw [QuotientGroup.eq]` and read the new goal.
2. Rewrite x ∈ ⊥ with `Subgroup.mem_bot` (Skill: The fields of Subgroup; LC25 Lecture 11,
   lines 226-227).
3. Finish with `inv_mul_eq_one`. It says a⁻¹ * b = 1 ↔ a = b.
-/

-- For the smallest subgroup ⊥ = {1}, two cosets are equal only when the elements are equal.
example {G : Type*} [Group G] (a b : G) :
    (a : G ⧸ (⊥ : Subgroup G)) = (b : G ⧸ (⊥ : Subgroup G)) ↔ a = b := by
  sorry

/-! ### Drill 5: Cosets of the whole group

Skill: Cosets and QuotientGroup.eq. You change an equality of cosets into a membership. Then
you prove the membership.

What to try:
1. Write `rw [QuotientGroup.eq]` and read the new goal.
2. The new goal says that an element is in ⊤. Every element is in ⊤ (Skill: The fields of
   Subgroup).
3. Close the membership with `exact Subgroup.mem_top _`. The lemma Subgroup.mem_top x says
   x ∈ ⊤. Its input x is explicit (round brackets). The sign _ tells Lean to find x from the
   goal. The term `trivial` also works (Skill: The fields of Subgroup).
-/

-- For the whole group ⊤, any two cosets are equal.
example {G : Type*} [Group G] (a b : G) :
    (a : G ⧸ (⊤ : Subgroup G)) = (b : G ⧸ (⊤ : Subgroup G)) := by
  sorry

/-! ### Drill 6: Equiv.ofBijective

Skill: Equiv.ofBijective. You build an equivalence from a function and a proof that the
function is bijective.

What to try:
1. Write `apply Equiv.ofBijective` with the function from the comment, in brackets. Then
   split Function.Bijective with `constructor`.
2. For injectivity, write `intro a b h`. Split both Booleans with `cases a <;> cases b`.
   Close all four cases with `<;> simp_all`. simp_all simplifies the goal and all
   hypotheses together.
3. For surjectivity, write `intro i` and `fin_cases i`. Give a Boolean for each value of i.
-/

-- The function false ↦ 0, true ↦ 1 is a bijection Bool → Fin 2.
-- In Lean: fun b : Bool => if b then (1 : Fin 2) else 0
noncomputable example : Bool ≃ Fin 2 := by
  sorry

/-! ### Drill 7: The action laws

Skill: Group actions with MulAction. You calculate with • by the two action laws.

What to try:
1. Join the two actions into one with `rw [smul_smul]`.
2. Simplify g * g⁻¹ with `mul_inv_cancel`. It says a * a⁻¹ = 1.
3. Finish with `one_smul`.
-/

-- In every group action, g undoes g⁻¹.
example {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    g • (g⁻¹ • x) = x := by
  sorry

/-! ### Drill 8: Read the type of MulAction.compHom

Skill: Read the type of MulAction.compHom. You read a Mathlib type. You name its inputs and
its output. You do not build an action in this drill.

What to try:
1. Put the cursor on `#check` and read the type in the Infoview.
2. Under the `#check` line, write a comment. In it, name each input and its kind of bracket:
   round, curly or square.
3. In the same comment, name the output type. It comes after the last colon.
-/

#check MulAction.compHom

/-! ### Drill 9: Read the type of Equiv.mulAction

Skill: Read the type of Equiv.mulAction. You read a Mathlib type. You name its explicit
inputs. You do not build an action in this drill.

What to try:
1. Put the cursor on the first `#check` and read the type. Under the `#check` lines, write a
   comment that names the explicit inputs (round brackets).
2. Read the type of Equiv.smul_def. Write the new action in words in the comment.
-/

#check Equiv.mulAction
#check Equiv.smul_def

/-! ## Part C: Your project nodes

Q1, Q2 and Q3 are stretch goals. Start them only after THM works.
Part C gives the mathematics, the two hints of the blueprint and the skills of this file.
It contains no Lean code. You write all project code yourself.
The blueprint is the file LeanCourse26/Projects/Iwasawa/blueprint.html.

Reminder of the nodes that Q1, Q2 and Q3 use. The text comes from the blueprint.
- THM (the main theorem, Goldfeld Prop. 1.2.6): every g ∈ GL(n, ℝ) is z·k·d with z ∈ hⁿ,
  k ∈ O(n) and d ∈ Zₙ. The factor z is unique. The factors k and d are unique up to ±I.
- E (existence): for every g ∈ GL(n, ℝ), there are z ∈ hⁿ, k ∈ O(n) and d ∈ Zₙ with
  g = z·k·d.
- U3 (uniqueness of z): if z·k·d = z′·k′·d′ with z, z′ ∈ hⁿ, k, k′ ∈ O(n), d = δI and
  d′ = δ′I (δ, δ′ ≠ 0), then z = z′.
- D3 and H1: hⁿ is the generalized upper half-plane. A matrix z is in hⁿ exactly when z is
  upper triangular, each diagonal entry zᵢᵢ is positive, and the bottom-right entry zₙₙ is 1.
  For such a z, the determinant det z is positive. So z is invertible and gives an element of
  GL(n, ℝ).
- M1: GL(n, ℝ) is the group of invertible real n × n matrices. In Lean it is GL (Fin n) ℝ.
  An element g is a unit (an invertible element). Its matrix is the coercion
  (g : Matrix (Fin n) (Fin n) ℝ). The lemmas Matrix.GeneralLinearGroup.coe_mul, coe_one and
  coe_inv move this coercion through products, the identity and inverses.
  Matrix.GeneralLinearGroup.mkOfDetNeZero makes an element of GL from a matrix with det ≠ 0.
- M2: O(n) is the orthogonal group: the matrices k with k·kᵀ = I. Equivalently kᵀ·k = I.
- M7: (AB)ᵀ = BᵀAᵀ, (A⁻¹)ᵀ = (Aᵀ)⁻¹, (AB)⁻¹ = B⁻¹A⁻¹, A·B = I gives A⁻¹ = B, and
  (√a)² = a for a ≥ 0. In Lean, A⁻¹ exists for every square matrix. When det A is not a
  unit, Mathlib sets A⁻¹ = 0. So each rule that cancels A·A⁻¹ needs a proof that A is
  invertible.
- D4: Zₙ is the set of scalar matrices δ·I with δ ∈ ℝ and δ ≠ 0.
- M8 lists these Mathlib names for quotients and actions: QuotientGroup.eq,
  MulAction.quotient, MulAction.left_quotientAction, Equiv.mulAction, Equiv.ofBijective,
  MulAction.compHom and Matrix.GeneralLinearGroup.map.
- GL(n, ℤ) is the group of n × n integer matrices with an integer inverse (det = ±1). In Lean
  it is GL (Fin n) ℤ.
- A ring homomorphism R →+* S is a map between two rings that keeps +, *, 0 and 1.
- In the plans, c_g and c_h mean c with the index g and c with the index h.

When you are stuck: open the two hints of the node in the blueprint. Or send the file and the
line to Claude for one hint.
-/

/-! ### Q1: The subgroup H = O(n)·Zₙ

Uses the blueprint nodes M1, M2, M8, D4 and M7.

Target in words: the matrices k·d form a subgroup of GL(n, ℝ). They are exactly the g for
which g·gᵀ is a positive multiple of I.

Statement in mathematics:
  H := { g ∈ GL(n, ℝ) : g·gᵀ = c·I for some c > 0 }.
  H is a subgroup, and g ∈ H ⟺ g = k·d with k ∈ O(n) and d ∈ Zₙ.

Plan in mathematics:
  1. (k·δI)(k·δI)ᵀ = δ²·I with δ² > 0.
  2. If g·gᵀ = c·I, put k := (√c)⁻¹·g. Then k·kᵀ = I and g = k·(√c·I).
  3. Products: (gh)(gh)ᵀ = g·(c_h I)·gᵀ = c_g c_h·I.
  4. Inverses: g·gᵀ = c·I gives gᵀ·g = c·I, so g⁻¹·(g⁻¹)ᵀ = (gᵀ·g)⁻¹ = c⁻¹·I.

Hint 1: Define H as a term of type `Subgroup` with the `where` syntax for structures (LC25
  Lecture 7 builds structures this way). Its fields are the carrier and the three closure
  proofs. LC25 Lecture 11 shows how to use subgroups, but it does not build one.

Hint 2: For the inverse field, first show gᵀ·g = c·I from g·gᵀ = c·I: multiply by g⁻¹ on the
  left and by g on the right.

Skills you need:
- Part A: Skill: Build a structure with where. Skill: The fields of Subgroup.
- Part B: Drill 1, Drill 2 and Drill 3.
- The facts of the nodes M1, M2, M7, M8 and D4 (see the reminder at the top of Part C).

Where you write it: in your own project file for the result nodes, after THM. The blueprint
does not fix the name of this file. You create it yourself. The file must contain or import
your definition of Zₙ (D4). Do not write Q1 in Warmup.lean (that file is for the warm-up
nodes), in Playground.lean or in this guide.
-/

/-! ### Q2: hⁿ ≃ GL(n, ℝ) ⧸ H (stretch)

Uses the blueprint nodes E, U3, H1, Q1 and M8.

Target in words: each coset g·H contains exactly one matrix of hⁿ.

Statement in mathematics:
  The map hⁿ → GL(n, ℝ) ⧸ H, z ↦ z·H, is a bijection.

Plan in mathematics:
  1. z ∈ hⁿ is invertible (H1).
  2. Surjective: g = z·k·d (E) and k·d ∈ H, so g·H = z·H.
  3. Injective: z·H = z′·H gives z⁻¹·z′ ∈ H, so z′ = z·k·d. Then U3 with k′ = I and d′ = I
     gives z = z′.

Hint 1: Coset equality is `QuotientGroup.eq`: (a : G ⧸ H) = b ↔ a⁻¹·b ∈ H.

Hint 2: `Equiv.ofBijective` builds the equivalence from a function and a proof of
  `Function.Bijective` (injective and surjective).

Skills you need:
- Part A: Skill: Logic with ↔, ∧ and ∃. Skill: Cosets and QuotientGroup.eq.
  Skill: Equiv, a bijection with its inverse. Skill: Equiv.ofBijective.
  Skill: A set as a type (subtype). Skill: Case analysis on a finite type (for the drills).
- Part B: the coset drills and the Equiv drill (general practice).
- Your results Q1, E, U3 and H1.

Where you write it: in the same project file as Q1, after Q1. The file must contain or import
your definition of hⁿ (D3) and your theorems E, U3 and H1. Do not write Q2 in Warmup.lean, in
Playground.lean or in this guide.
-/

/-! ### Q3: GL(n, ℤ) acts on hⁿ (stretch)

Uses the blueprint nodes Q2 and M8.

Target in words: integer matrices move points of hⁿ. The point γ·z is the hⁿ-part of the
product γz.

Statement in mathematics:
  GL(n, ℤ) acts on hⁿ by γ·z := the unique z″ ∈ hⁿ with γz ∈ z″·H.

Plan in mathematics:
  1. GL(n, ℝ) acts on GL(n, ℝ) ⧸ H by left multiplication.
  2. Move this action to hⁿ along the bijection Q2.
  3. Restrict it to GL(n, ℤ) along the inclusion GL(n, ℤ) → GL(n, ℝ).

Hint 1: Mathlib already has the action on the quotient (`MulAction.quotient`). You do not
  check the action axioms by hand.

Hint 2: Two moves remain. First, move the action from GL(n, ℝ) ⧸ H to hⁿ along the bijection
  of Q2. Second, turn the action of GL(n, ℝ) into an action of GL(n, ℤ) along a group
  homomorphism. For each move, find the Mathlib function in the M8 list. Build the
  homomorphism GL(n, ℤ) → GL(n, ℝ) yourself: which ring homomorphism ℤ → ℝ do you need?

Skills you need:
- Part A: Skill: Group actions with MulAction. Skill: A group acts on itself.
  Skill: A set as a type (subtype). Skill: Equiv, a bijection with its inverse.
  How to read a Mathlib type (the #check lines of Part A).
- Your result Q2.

Where you write it: in the same project file as Q2, after Q2. Do not write Q3 in Warmup.lean,
in Playground.lean or in this guide.
-/

/-! ## Part D: Common errors

  Message in Lean: Fields missing: `inv_mem'`
  What it means:   Your where block does not give every field.
  What to do:      Add the missing field. Write `:= by sorry` first. Then fill it in.

  Message in Lean: `mul_mem` is not a field of structure `Subgroup`
  What it means:   The field name is wrong. The proof fields that build a subgroup end with '.
  What to do:      Use carrier, mul_mem', one_mem' and inv_mem'. For AddSubgroup, use
                   add_mem', zero_mem' and neg_mem'.

  Message in Lean: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  What it means:   The left side of the lemma does not occur in the goal in this form.
  What to do:      Read the goal in the Infoview. Unfold set membership with
                   `simp only [Set.mem_ofPred_eq] at *`. Or try `rw [← lemma]`.

  Message in Lean: `Set.mem_setOf_eq` has been deprecated
  What it means:   This is a warning. Mathlib renamed the lemma.
  What to do:      Use Set.mem_ofPred_eq.

  Message in Lean: unsolved goals
  What it means:   A `by` block ends, but some goals remain. For example, one case after
                   `cases` or `fin_cases` is still open.
  What to do:      Close every case. Use `<;>`, or one `·` for each case.

  Message in Lean: failed to compile definition, consider marking it as 'noncomputable'
  What it means:   You use Equiv.ofBijective. Lean cannot run its inverse function.
  What to do:      Write noncomputable in front of def or example.

  Message in Lean: failed to synthesize, followed by MulAction ... or HSMul ...
  What it means:   Lean found no instance for an input in square brackets.
  What to do:      Test the instance with #synth. If you cannot supply it, send the file and
                   the line to Claude for one hint.

  Message in Lean: Type mismatch, with Function.Bijective in the message
  What it means:   Your proof does not fit Bijective f for this f.
  What to do:      Bijective f is Injective f ∧ Surjective f. Use constructor. Then prove
                   both parts for the same f.

  Message in Lean: Unknown identifier `Bijective`
  What it means:   The namespace Function is not open in your file.
  What to do:      Write Function.Bijective. Or add the line open Function (Bijective) after
                   the line import Mathlib.
-/

/-! ## Part E: Solutions of the drills

Open only after you tried.
-/

/-! ### Solution of Drill 1 -/

example : Bool ≃ Bool where
  toFun := fun b => !b
  invFun := fun b => !b
  -- Goal: left_inv means invFun (toFun b) = b for every b.
  -- Goal: after `cases b`, b is false or true. The two sides compute to the same Boolean.
  -- So `rfl` closes each goal.
  left_inv := by
    intro b
    cases b <;> rfl
  -- Goal: right_inv means toFun (invFun b) = b for every b. The same steps work.
  right_inv := by
    intro b
    cases b <;> rfl

/-! ### Solution of Drill 2 -/

example : AddSubgroup ℤ where
  carrier := {n | Even n}
  -- Goal: after `simp only`, ha : Even a, hb : Even b, ⊢ Even (a + b).
  -- Note: `Even.add` turns Even a and Even b into Even (a + b).
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    exact Even.add ha hb
  -- Note: simp knows the lemma Even.zero.
  zero_mem' := by
    simp
  -- Note: `Even.neg` turns Even a into Even (-a).
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    exact Even.neg ha

-- Note: Mathlib has the same subgroup for every commutative additive group as
-- AddSubgroup.even (.lake/packages/mathlib/Mathlib/Algebra/Group/Subgroup/Even.lean,
-- lines 75-80). Mathlib makes AddSubgroup.even from Subgroup.square with to_additive.

/-! ### Solution of Drill 3 -/

example {G : Type*} [CommGroup G] : Subgroup G where
  carrier := {g | g ^ 2 = 1}
  -- Goal: after `simp only`, ha : a ^ 2 = 1, hb : b ^ 2 = 1, ⊢ (a * b) ^ 2 = 1.
  -- Goal: mul_pow gives a ^ 2 * b ^ 2 = 1. Then ha and hb give 1 * 1 = 1.
  -- Goal: one_mul gives 1 = 1. `rw` closes it with rfl.
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_pow, ha, hb, one_mul]
  one_mem' := by
    simp
  -- Goal: inv_pow gives (a ^ 2)⁻¹ = 1. Then ha gives 1⁻¹ = 1. inv_one gives 1 = 1.
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [inv_pow, ha, inv_one]

-- Note: mul_pow says (a * b) ^ n = a ^ n * b ^ n. It needs a commutative multiplication, so
-- the drill uses CommGroup. inv_pow says a⁻¹ ^ n = (a ^ n)⁻¹.

/-! ### Solution of Drill 4 -/

example {G : Type*} [Group G] (a b : G) :
    (a : G ⧸ (⊥ : Subgroup G)) = (b : G ⧸ (⊥ : Subgroup G)) ↔ a = b := by
  -- Goal: QuotientGroup.eq changes ↑a = ↑b into a⁻¹ * b ∈ ⊥.
  -- Goal: Subgroup.mem_bot changes it into a⁻¹ * b = 1. inv_mul_eq_one changes it into a = b.
  -- Goal: then the goal is a = b ↔ a = b. `rw` closes it with rfl.
  rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]

/-! ### Solution of Drill 5 -/

example {G : Type*} [Group G] (a b : G) :
    (a : G ⧸ (⊤ : Subgroup G)) = (b : G ⧸ (⊤ : Subgroup G)) := by
  -- Goal: QuotientGroup.eq changes ↑a = ↑b into a⁻¹ * b ∈ ⊤.
  rw [QuotientGroup.eq]
  -- Goal: every element is in ⊤. Lean finds the value a⁻¹ * b for the placeholder _.
  exact Subgroup.mem_top _

/-! ### Solution of Drill 6 -/

noncomputable example : Bool ≃ Fin 2 := by
  -- Goal: after `apply`, the Infoview shows ⊢ Bijective fun b ↦ if b = true then 1 else 0. It
  -- shows Bijective without the prefix Function because of the line open Function (Bijective).
  -- Lean writes the Bool condition b as b = true.
  apply Equiv.ofBijective (fun b : Bool => if b then (1 : Fin 2) else 0)
  -- Goal: `constructor` splits it into injectivity and surjectivity.
  constructor
  -- Goal: in two cases a and b are equal, so the goal is true at once. In the other two
  -- cases simp_all changes h into 0 = 1 or 1 = 0 in Fin 2. These are false, so simp_all
  -- closes the goal.
  · intro a b h
    cases a <;> cases b <;> simp_all
  -- Goal: for surjectivity, false maps to 0 and true maps to 1.
  · intro i
    fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-! ### Solution of Drill 7 -/

example {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    g • (g⁻¹ • x) = x := by
  -- Goal: smul_smul gives (g * g⁻¹) • x = x. mul_inv_cancel gives 1 • x = x.
  -- Goal: one_smul gives x = x. `rw` closes it with rfl.
  rw [smul_smul, mul_inv_cancel, one_smul]

-- Note: Mathlib proves its lemma smul_inv_smul in the same way
-- (.lake/packages/mathlib/Mathlib/Algebra/Group/Action/Defs.lean, lines 501-502).

/-! ### Solution of Drill 8 -/

#check MulAction.compHom
-- {M} and {N}: curly brackets. Lean finds them.
-- (α): round brackets. You give it.
-- [Monoid M], [MulAction M α], [Monoid N]: square brackets. Instance search finds them.
-- (g : N →* M): round brackets. You give it. It is the last explicit input.
-- Output: MulAction N α

/-! ### Solution of Drill 9 -/

#check Equiv.mulAction
#check Equiv.smul_def
-- Explicit inputs: (M) and (e : α ≃ β). The types α and β are implicit.
-- Equiv.smul_def: n • x = e.symm (n • e x).

end Guide05
