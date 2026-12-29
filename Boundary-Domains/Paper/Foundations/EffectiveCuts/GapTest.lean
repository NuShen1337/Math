import Paper.Foundations.EffectiveCuts.SoftTest

/-! # The extra universal order in the gap comparison -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem compare_all_orders (T : Graph) (s : ℚ) :
    GapHigh (T,s) ↔ ∀ d : ℕ, T.S (d+1) 0 + (s:ℝ) ≤ T.a := by
  change (s:ℝ) ≤ T.a - T.A ↔ _
  constructor
  · intro h d
    have hs : T.S (d+1) 0 ≤ T.A := optimum_le_envelope _ _ (Nat.succ_pos d) le_rfl
    linarith
  · intro h
    rw [le_sub_comm]
    apply envelope_le le_rfl
    intro d hd P hp
    cases d with
    | zero => exact (Nat.lt_irrefl 0 hd).elim
    | succ d => exact hp.le_optimum.trans (le_sub_iff_add_le.mpr (h d))

theorem gap_level (q : Computes Zero query) : PiTwo GapHigh := by
  have hw : Run Zero (fun z : Threshold × ℕ => value (z.1.1,z.2+1,0)) :=
    Run.fst.left.finite_value Run.snd.succ (.const 0) q
  have hp := (high_level q).comp (Run.fst.left.pair (hw.qadd Run.fst.right))
  apply (PiTwo.all_nat hp).ext
  rintro ⟨T,s⟩
  rw [compare_all_orders]
  apply forall_congr'
  intro d
  change ((value (T,d+1,0)+s : ℚ) : ℝ) ≤ T.a ↔ _
  rw [Rat.cast_add,value_eq _ (Nat.succ_pos d) le_rfl,Rat.cast_zero]

theorem fixed_gap_level (q : Computes Zero query) (δ : ℚ) : PiTwo (GapAt δ) := by
  exact (gap_level q).comp (Run.id.pair (.const δ))

end BoundaryDomains.Effective
