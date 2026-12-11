import Theoretical.Source.SourceMap

/-!
# Boolean and slack arithmetic of the original iO compiler

These are the three NAND clauses of original §4.2, including duplicated
literals, and the two-bit slack equation `l₁+l₂+l₃-s₁-2s₂=1`.
There is no cryptographic or compiler-correctness assumption in this module.
-/
namespace NuSeal.Compiler

/-- The original positive-coordinate encoding of one Boolean bit. -/
def bitInt (b : Bool) : Int := if b then 1 else 0

theorem bitInt_cases (b : Bool) : bitInt b = 0 ∨ bitInt b = 1 := by
  cases b <;> simp [bitInt]

theorem bitInt_nonneg (b : Bool) : 0 ≤ bitInt b := by
  cases b <;> norm_num [bitInt]

theorem bitInt_le_one (b : Bool) : bitInt b ≤ 1 := by
  cases b <;> norm_num [bitInt]

theorem bitInt_complement (b : Bool) : bitInt b + bitInt (!b) = 1 := by
  cases b <;> norm_num [bitInt]

theorem bitInt_pair_norm (b : Bool) : bitInt b ^ 2 + bitInt (!b) ^ 2 = 1 := by
  cases b <;> norm_num [bitInt]

/-- Literal polarity `true` selects the variable, `false` its complement. -/
structure Literal (V : Type*) where
  wire : V
  positive : Bool
  deriving DecidableEq

def Literal.eval {V : Type*} (l : Literal V) (a : V → Bool) : Bool :=
  if l.positive then a l.wire else !(a l.wire)

def Literal.coord {V : Type*} (l : Literal V) (a abar : V → Int) : Int :=
  if l.positive then a l.wire else abar l.wire

structure Clause (V : Type*) where
  first : Literal V
  second : Literal V
  third : Literal V
  deriving DecidableEq

def Clause.eval {V : Type*} (C : Clause V) (a : V → Bool) : Bool :=
  C.first.eval a || C.second.eval a || C.third.eval a

def Clause.literalSum {V : Type*} (C : Clause V) (a abar : V → Int) : Int :=
  C.first.coord a abar + C.second.coord a abar + C.third.coord a abar

def positive {V : Type*} (v : V) : Literal V := ⟨v, true⟩
def negative {V : Type*} (v : V) : Literal V := ⟨v, false⟩
def unitClause {V : Type*} (l : Literal V) : Clause V := ⟨l,l,l⟩

def nandFirst {V : Type*} (x z : V) : Clause V :=
  ⟨positive x, positive z, positive z⟩
def nandSecond {V : Type*} (y z : V) : Clause V :=
  ⟨positive y, positive z, positive z⟩
def nandThird {V : Type*} (x y z : V) : Clause V :=
  ⟨negative x, negative y, negative z⟩

theorem unitClause_iff {V : Type*} (l : Literal V) (a : V → Bool) :
    (unitClause l).eval a = true ↔ l.eval a = true := by
  simp [unitClause, Clause.eval]

/-- Exact gate equivalence, not merely completeness for the honest assignment. -/
theorem nand_clauses_iff {V : Type*} (x y z : V) (a : V → Bool) :
    ((nandFirst x z).eval a = true ∧
      (nandSecond y z).eval a = true ∧
      (nandThird x y z).eval a = true) ↔ a z = !(a x && a y) := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [nandFirst, nandSecond, nandThird, Clause.eval, Literal.eval,
      positive, negative, hx, hy, hz]

/-- The unique binary encoding of `number of true literals - 1`. -/
def slackLow (x y z : Bool) : Bool :=
  (bitInt x + bitInt y + bitInt z == 2)
def slackHigh (x y z : Bool) : Bool := x && y && z

theorem slack_complete (x y z : Bool) (h : (x || y || z) = true) :
    bitInt x + bitInt y + bitInt z - bitInt (slackLow x y z) -
      2 * bitInt (slackHigh x y z) = 1 := by
  cases x <;> cases y <;> cases z <;>
    norm_num [slackLow, slackHigh, bitInt] at *

theorem slack_sound (x y z u v : Bool)
    (h : bitInt x + bitInt y + bitInt z - bitInt u - 2 * bitInt v = 1) :
    (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;>
    norm_num [bitInt] at *

theorem slack_unique (x y z u v : Bool)
    (h : bitInt x + bitInt y + bitInt z - bitInt u - 2 * bitInt v = 1) :
    u = slackLow x y z ∧ v = slackHigh x y z := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;>
    norm_num [bitInt, slackLow, slackHigh] at *

theorem slack_residual_bounds (x y z u v : Bool) :
    -4 ≤ bitInt x + bitInt y + bitInt z - bitInt u - 2 * bitInt v - 1 ∧
    bitInt x + bitInt y + bitInt z - bitInt u - 2 * bitInt v - 1 ≤ 2 := by
  have := bitInt_nonneg x; have := bitInt_nonneg y; have := bitInt_nonneg z
  have := bitInt_nonneg u; have := bitInt_nonneg v
  have := bitInt_le_one x; have := bitInt_le_one y; have := bitInt_le_one z
  have := bitInt_le_one u; have := bitInt_le_one v
  omega

theorem modular_slack_sound (q : Int) (hq : 4 < q) (x y z u v : Bool)
    (h : Int.ModEq q (bitInt x + bitInt y + bitInt z - bitInt u -
      2 * bitInt v) 1) : (x || y || z) = true := by
  have hb := slack_residual_bounds x y z u v
  have he := congruence_lift q _ 1 (by omega) h (by
    rw [abs_lt]; omega)
  exact slack_sound x y z u v he

theorem literal_coord_bitInt {V : Type*} (l : Literal V) (a : V → Bool) :
    l.coord (fun i => bitInt (a i)) (fun i => bitInt (!(a i))) =
      bitInt (l.eval a) := by
  cases h : l.positive <;> simp [Literal.coord, Literal.eval, h]

theorem clause_literalSum_bitInt {V : Type*} (C : Clause V) (a : V → Bool) :
    C.literalSum (fun i => bitInt (a i)) (fun i => bitInt (!(a i))) =
      bitInt (C.first.eval a) + bitInt (C.second.eval a) +
        bitInt (C.third.eval a) := by
  simp [Clause.literalSum, literal_coord_bitInt]

end NuSeal.Compiler
