import Theoretical.Compiler.CompilerPipeline

/-!
# Canonicality of every bounded compiler answer

The old extraction theorem proves that an arbitrary legal answer yields an
accepting input. This file proves the missing reverse identity: the entire
answer is the forward encoding of that input, including slack bits, pins,
filler and all nonconstant coefficients. No extra Booleanity premise is used.
-/
namespace NuSeal.Compiler

theorem Answer.ext_fields {V P F K : Type*} (a b : Answer V P F K)
    (hp : a.positive = b.positive) (hn : a.negative = b.negative)
    (hpin : a.pins = b.pins) (hf : a.filler = b.filler) : a = b := by
  cases a
  cases b
  cases hp
  cases hn
  cases hpin
  cases hf
  rfl

theorem modular_slack_unique (q : Int) (hq : 4 < q) (x y z u v : Bool)
    (h : Int.ModEq q (bitInt x + bitInt y + bitInt z - bitInt u -
      2 * bitInt v) 1) :
    u = slackLow x y z ∧ v = slackHigh x y z := by
  have hb := slack_residual_bounds x y z u v
  have he := congruence_lift q _ 1 (by omega) h (by
    rw [abs_lt]
    omega)
  exact slack_unique x y z u v he

/-- Every legal coefficient vector is its unique canonical forward encoding.
This strengthens sound extraction to a retraction in both directions. -/
theorem every_answer_canonical {V C P F K : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (clauses : C → Clause V) (pin : P → Int) (zero : K) (q B : Int)
    (hB : 0 ≤ B) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (hpin : ∀ p, |pin p| ≤ B)
    (hbudget : energy pin + Fintype.card (ExtendedVar V C) = B ^ 2)
    (a : Answer (ExtendedVar V C) P F K)
    (ha : compileRelation clauses pin zero q B a) :
    a = forward clauses pin zero (extract a zero) := by
  have hpairs := a.lift_pair_rows zero q B hB hq ha.2.2.2 ha.1
  have hpins := a.lift_pin_rows zero pin q B hB hq ha.2.2.2 hpin ha.2.1
  have hsat := a.norm_saturation zero pin B hpairs hpins hbudget ha.2.2.2
  have hcoords := extractAll_coordinates a zero hsat.1
  have hslack : ∀ c, extractAll a zero (.inr (c, false)) =
        slackLow ((clauses c).first.eval (extract a zero))
          ((clauses c).second.eval (extract a zero))
          ((clauses c).third.eval (extract a zero)) ∧
      extractAll a zero (.inr (c, true)) =
        slackHigh ((clauses c).first.eval (extract a zero))
          ((clauses c).second.eval (extract a zero))
          ((clauses c).third.eval (extract a zero)) := by
    intro c
    have hrow := ha.2.2.1 c zero
    simp only [clauseRow, constantCoeff, ite_true] at hrow
    simp_rw [hcoords.1, hcoords.2] at hrow
    change Int.ModEq q ((clauses c).literalSum
      (fun v => bitInt (extract a zero v)) (fun v => bitInt (!(extract a zero v))) -
      bitInt (extractAll a zero (.inr (c, false))) -
      2 * bitInt (extractAll a zero (.inr (c, true)))) 1 at hrow
    rw [clause_literalSum_bitInt] at hrow
    exact modular_slack_unique q hq4 _ _ _ _ _ hrow
  have hall : extractAll a zero = extendedAssignment clauses (extract a zero) := by
    funext i
    rcases i with v | ⟨c, b⟩
    · rfl
    · cases b
      · exact (hslack c).1
      · exact (hslack c).2
  apply Answer.ext_fields
  · funext i k
    by_cases hk : k = zero
    · subst k
      simpa only [forward, constantCoeff, ite_true, hall] using hcoords.1 i
    · simpa only [forward, constantCoeff, ite_eq_right hk] using (hsat.2.1 i k hk).1
  · funext i k
    by_cases hk : k = zero
    · subst k
      simpa only [forward, constantCoeff, ite_true, hall] using hcoords.2 i
    · simpa only [forward, constantCoeff, ite_eq_right hk] using (hsat.2.1 i k hk).2
  · funext p k
    exact hpins p k
  · funext f k
    exact hsat.2.2 f k

/-- The graph's complete accepting execution, including all slack tracks, is
uniquely determined by the extracted input. -/
theorem PinnedProgram.Fwd_Ext {n m : Nat} (p : PinnedProgram n m)
    (B q : Nat) {F : Type*} [Fintype F]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (a : p.RawAnswer B F) (ha : p.Comp B q a) :
    p.Fwd B F (p.Ext B a) = a := by
  have hc := every_answer_extracts p.clauseTable (pinProfile (p.pinRemainder B)) 0
    q B (Int.natCast_nonneg _) (by exact_mod_cast hq) (by exact_mod_cast hq4)
    (pinProfile_abs_le B p.booleanCount) (p.generated_budget B hB) a ha
  have hclauses : ∀ c ∈ p.clauses, c.eval (extract a 0) = true := by
    intro c hcList
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hcList
    simpa only [clauseTable, hi] using hc i
  have heval := p.program.every_assignment_evaluates (extract a 0)
    ((p.clauses_iff _).mp hclauses).1
  have hcanonical := every_answer_canonical p.clauseTable (pinProfile (p.pinRemainder B)) 0
    q B (Int.natCast_nonneg _) (by exact_mod_cast hq) (by exact_mod_cast hq4)
    (pinProfile_abs_le B p.booleanCount) (p.generated_budget B hB) a ha
  unfold PinnedProgram.Fwd PinnedProgram.Ext
  rw [heval]
  exact hcanonical.symm

end NuSeal.Compiler
