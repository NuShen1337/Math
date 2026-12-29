import Paper.Foundations.Safe.WindowLower
import Theoretical.Foundations.Oracle.Halting
import Paper.Foundations.FiniteTest.CapQuery
import Paper.Foundations.Resources.Stability

/-! # An oracle test for a failed budget -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {T : A → Graph} {z r : A → ℚ}

theorem envelope_le_test (q : Computes Zero query) (hx : Run X jump)
    (ht : Run X T) (hz : Run X z) (hr : Run X r) (hp : ∀ a, 0 ≤ z a) :
    Computes X (fun a => (T a).B (z a) ≤ (r a : ℝ)) := by
  apply (((window_lower q).decided hx).comp (ht.pair (hz.pair hr))).not.ext
  intro a
  exact (not_congr (and_iff_right (hp a))).trans not_lt

theorem cap_test (q : Computes Zero query) (hx : Run X jump)
    (ht : Run X T) (hz : Run X z) (hr : Run X r) (hp : ∀ a, 0 ≤ z a) :
    Computes X (fun v : A × ℕ => 0 < v.2 ∧
      (T v.1).B (z v.1) - (r v.1:ℝ) ≤ capped .complex (T v.1).G.Adj v.2 (z v.1)) := by
  have h1 : Run X (fun v : A × ℕ => T v.1) := ht.comp Run.fst
  have h2 : Run X (fun v : A × ℕ => z v.1) := hz.comp Run.fst
  have hc := (h1.finite_cap Run.snd h2 q).qadd (hr.comp Run.fst)
  have hle := envelope_le_test q hx h1 h2 hc (fun v => hp v.1)
  refine (((Run.const 0).nlt Run.snd).and hle).ext ?_
  rintro ⟨a,d⟩
  exact and_congr_right (fun hd => by
    dsimp
    rw [Rat.cast_add,cap_eq _ hd (hp _),sub_le_iff_le_add])

theorem cap_exists (T : Graph) {z η : ℚ} (hz : 0 ≤ z) (he : 0 < η) :
    ∃ d, 0 < d ∧ T.B z - (η:ℝ) ≤ capped .complex T.G.Adj d z := by
  have hp : T.B z - (η:ℝ) < T.B z := sub_lt_self _ (Rat.cast_pos.mpr he)
  obtain ⟨d,hd,hu⟩ := (envelope_gt_iff (Rat.cast_nonneg.mpr hz)).mp hp
  exact ⟨d,hd,hu.le.trans (optimum_le_capped _ _ (Rat.cast_nonneg.mpr hz) hd le_rfl)⟩

end BoundaryDomains.Effective
