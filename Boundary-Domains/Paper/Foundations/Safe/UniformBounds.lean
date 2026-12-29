import Paper.Foundations.Safe.MeasureEnvelope
import Theoretical.Foundations.EffectiveGraphs.CountGraph
import Theoretical.Foundations.Oracle.BoolSearch

/-! # One tolerance for all graphs of a given order -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem Graph.shrinks (T : Graph) {ε : ℝ} (he : 0 < ε) :
    ∃ j, T.B (dyadic j) - T.a < ε := by
  by_contra! h
  have hb : T.a + ε ≤ T.a := by
    apply le_soft
    intro z hz
    obtain ⟨j,hj⟩ := dyadic_small hz
    have h₁ : T.a + ε ≤ T.B (dyadic j) := by linarith [h j]
    exact h₁.trans (envelope_mono _ _ (dyadic_pos _).le hj.le)
  linarith

theorem Graph.smaller (T : Graph) {j k : ℕ} (h : j ≤ k) :
    T.B (dyadic k) ≤ T.B (dyadic j) := by
  apply envelope_mono _ _ (dyadic_pos _).le
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem all_graphs_shrink (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ j, ∀ m < 2^(Nat.pair n n), (fromBits n m).B (dyadic j) - (fromBits n m).a < ε := by
  obtain ⟨k,hk⟩ := bounded_stages
    (n := 2^(Nat.pair n n)) (fun m _ => (fromBits n m).shrinks he)
  refine ⟨k,fun m hm => ?_⟩
  obtain ⟨j,hj,hh⟩ := hk m hm
  exact lt_of_le_of_lt (sub_le_sub ((fromBits n m).smaller hj) le_rfl) hh

end BoundaryDomains.Effective
