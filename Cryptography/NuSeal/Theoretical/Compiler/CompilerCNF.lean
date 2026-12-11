import Theoretical.Compiler.CompilerNorm
import MathlibImports

/-!
# Concrete Comp/Fwd/Ext for the original three-literal core

`compileRelation` is a directly computed family of coefficientwise modular
linear equations and an integer squared norm. Its Boolean and two slack tracks
are separately indexed, so there is no hidden assumption that an answer is a
forward image. The public data are the CNF, modulus, radius, and pin profile.
-/
namespace NuSeal.Compiler
open scoped BigOperators

abbrev ExtendedVar (V C : Type*) := V ⊕ (C × Bool)

def extendedAssignment {V C : Type*} (clauses : C → Clause V) (x : V → Bool) :
    ExtendedVar V C → Bool
  | .inl v => x v
  | .inr (c, false) => slackLow ((clauses c).first.eval x)
      ((clauses c).second.eval x) ((clauses c).third.eval x)
  | .inr (c, true) => slackHigh ((clauses c).first.eval x)
      ((clauses c).second.eval x) ((clauses c).third.eval x)

def forward {V C P F K : Type*} [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (x : V → Bool) :
    Answer (ExtendedVar V C) P F K where
  positive i := constantCoeff zero (bitInt (extendedAssignment clauses x i))
  negative i := constantCoeff zero (bitInt (!(extendedAssignment clauses x i)))
  pins p := constantCoeff zero (pin p)
  filler _ _ := 0

def extractAll {V P F K : Type*} (a : Answer V P F K) (zero : K) (i : V) : Bool :=
  a.positive i zero == 1

def extract {V C P F K : Type*}
    (a : Answer (ExtendedVar V C) P F K) (zero : K) (i : V) : Bool :=
  extractAll a zero (.inl i)

def clauseRow {V C P F K : Type*} (clauses : C → Clause V)
    (a : Answer (ExtendedVar V C) P F K) (c : C) (k : K) : Int :=
  (clauses c).literalSum (fun v => a.positive (.inl v) k)
    (fun v => a.negative (.inl v) k) -
      a.positive (.inr (c, false)) k - 2 * a.positive (.inr (c, true)) k

/-- The core rows and the entire integer budget; all filler coordinates are
included even though their extra `[I | Z]` equations are not needed for soundness. -/
def compileRelation {V C P F K : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (q B : Int)
    (a : Answer (ExtendedVar V C) P F K) : Prop :=
  (∀ i k, Int.ModEq q (a.positive i k + a.negative i k) (constantCoeff zero 1 k)) ∧
  (∀ p k, Int.ModEq q (a.pins p k) (constantCoeff zero (pin p) k)) ∧
  (∀ c k, Int.ModEq q (clauseRow clauses a c k) (constantCoeff zero 1 k)) ∧
  a.normSq ≤ B ^ 2

theorem forward_pair_row {V C P F K : Type*} [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (x : V → Bool)
    (i : ExtendedVar V C) (k : K) :
    (forward (F := F) clauses pin zero x).positive i k +
      (forward (F := F) clauses pin zero x).negative i k = constantCoeff zero 1 k := by
  by_cases h : k = zero
  · simp [forward, constantCoeff, h, bitInt_complement]
  · simp [forward, constantCoeff, h]

theorem forward_clause_row {V C P F K : Type*} [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (x : V → Bool)
    (hx : ∀ c, (clauses c).eval x = true) (c : C) (k : K) :
    clauseRow clauses (forward (F := F) clauses pin zero x) c k =
      constantCoeff zero 1 k := by
  by_cases hk : k = zero
  · simp only [clauseRow, forward, constantCoeff, hk, ite_true, extendedAssignment]
    rw [clause_literalSum_bitInt]
    exact slack_complete _ _ _ (hx c)
  · simp [clauseRow, forward, constantCoeff, hk, Clause.literalSum, Literal.coord]

theorem forward_norm {V C P F K : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (x : V → Bool) :
    (forward (F := F) clauses pin zero x).normSq =
      (Fintype.card (ExtendedVar V C) : Int) + energy pin := by
  have he : ∀ i : ExtendedVar V C,
      (forward (F := F) clauses pin zero x).pairEnergy i = 1 := by
    intro i
    simp [Answer.pairEnergy, forward, constantCoeff, Finset.sum_add_distrib, bitInt_pair_norm]
  unfold Answer.normSq
  simp only [he]
  have hp : (forward (F := F) clauses pin zero x).pinEnergy = energy pin := by
    simp [Answer.pinEnergy, forward, energy, constantCoeff]
  have hf : (forward (F := F) clauses pin zero x).fillerEnergy = 0 := by
    simp [Answer.fillerEnergy, forward, energy]
  rw [hp, hf]
  simp

theorem forward_complete {V C P F K : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (q B : Int) (x : V → Bool)
    (hx : ∀ c, (clauses c).eval x = true)
    (hbudget : energy pin + Fintype.card (ExtendedVar V C) = B ^ 2) :
    compileRelation clauses pin zero q B (forward (F := F) clauses pin zero x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i k
    rw [forward_pair_row]
  · intro p k
    exact Int.ModEq.refl _
  · intro c k
    rw [forward_clause_row clauses pin zero x hx]
  · rw [forward_norm]
    omega

theorem extractAll_coordinates {V P F K : Type*}
    (a : Answer V P F K) (zero : K)
    (h : ∀ i, (a.positive i zero = 0 ∧ a.negative i zero = 1) ∨
      (a.positive i zero = 1 ∧ a.negative i zero = 0)) :
    (∀ i, a.positive i zero = bitInt (extractAll a zero i)) ∧
    (∀ i, a.negative i zero = bitInt (!(extractAll a zero i))) := by
  constructor <;> intro i <;> rcases h i with hi | hi <;>
    simp [extractAll, bitInt, hi.1, hi.2]

/-- The every-answer theorem: it consumes only the public equations and norm,
not a private forward trace and not a field postulating compiler correctness. -/
theorem every_answer_extracts {V C P F K : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (q B : Int)
    (hB : 0 ≤ B) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (hpin : ∀ p, |pin p| ≤ B)
    (hbudget : energy pin + Fintype.card (ExtendedVar V C) = B ^ 2)
    (a : Answer (ExtendedVar V C) P F K)
    (ha : compileRelation clauses pin zero q B a) :
    ∀ c, (clauses c).eval (extract a zero) = true := by
  have hpairs := a.lift_pair_rows zero q B hB hq ha.2.2.2 ha.1
  have hpins := a.lift_pin_rows zero pin q B hB hq ha.2.2.2 hpin ha.2.1
  have hsat := a.norm_saturation zero pin B hpairs hpins hbudget ha.2.2.2
  have hcoords := extractAll_coordinates a zero hsat.1
  intro c
  have hrow := ha.2.2.1 c zero
  simp only [clauseRow, constantCoeff, ite_true] at hrow
  simp_rw [hcoords.1, hcoords.2] at hrow
  change Int.ModEq q ((clauses c).literalSum
    (fun v => bitInt (extract a zero v)) (fun v => bitInt (!(extract a zero v))) -
    bitInt (extractAll a zero (.inr (c, false))) -
    2 * bitInt (extractAll a zero (.inr (c, true)))) 1 at hrow
  rw [clause_literalSum_bitInt] at hrow
  exact modular_slack_sound q hq4 _ _ _ _ _ hrow

theorem extract_forward {V C P F K : Type*} [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (x : V → Bool) :
    extract (forward (F := F) clauses pin zero x) zero = x := by
  funext v
  cases hx : x v <;> simp [extract, extractAll, forward, constantCoeff,
    extendedAssignment, bitInt, hx]

end NuSeal.Compiler
