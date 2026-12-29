import Theoretical.Foundations.Busy.LabelPadding
import Paper.Foundations.Padded.PaddedSignal

/-! # The exact maximum and a finite hitting order on every admissible padding -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

variable {F : Samples} {e n d : ℕ}

theorem Separated.true_score (h : Separated F) (e n : ℕ) :
    (F.pad e n).A = capValue (F.m e) (Halt e) := by
  rw [F.pad_label,Graph.A,label_strict]
  exact ((h.witness e).endpoints _).1

theorem Separated.soft_score (h : Separated F) (e n : ℕ) :
    (F.pad e n).a = (F.pad e n).A := by
  rw [h.true_score,F.pad_label,Graph.a,label_soft]
  exact ((h.witness e).endpoints _).2

theorem Separated.pad_hit (h : Separated F) (e n : ℕ) :
    ∃ d, 0 < d ∧ (F.pad e n).S d 0 = (F.pad e n).A := by
  obtain ⟨d,hd,he⟩ := (h.witness e).base_hit
  exact ⟨d,hd,by rw [h.true_score,F.padded_score]; exact (h.witness e).extend_hit _ hd he⟩

theorem Separated.flat (h : Separated F) (hn : F.N e ≤ n) :
    (F.pad e n).B (radius n) = (F.pad e n).A := by
  rw [h.true_score,F.padded_value]
  exact ((h.witness e).window _ (Rat.cast_nonneg.mpr (radius_nonneg n)) (h.rho hn)).1

theorem Separated.value_le (h : Separated F) (hn : F.N e ≤ n) (hd : 0 < d) :
    (F.pad e n).S d (radius n) ≤ (F.pad e n).A := by
  rw [← h.flat hn]
  exact optimum_le_envelope _ _ hd (Rat.cast_nonneg.mpr (radius_nonneg _))

theorem hit_iff (T : Graph) (d : ℕ) :
    succeeds .hit T d ↔ 0 < d ∧ T.S d 0 = T.A := by
  simp only [succeeds,Aim.slack,Aim.z,Rat.cast_zero,sub_zero]
  exact ⟨fun h => ⟨h.1,le_antisymm (optimum_le_envelope _ _ h.1 le_rfl) h.2⟩,
    fun h => ⟨h.1,h.2.ge⟩⟩

theorem strict_to_near {T : Graph} (hs : succeeds .hit T d) : succeeds .near T d := by
  obtain ⟨hd,he⟩ := (hit_iff T d).mp hs
  refine ⟨hd,?_⟩
  simp only [Aim.slack,Rat.cast_one,Aim.z]
  have hb : T.S d 0 ≤ T.S d (radius T.n) :=
    optimum_mono _ _ _ le_rfl (Rat.cast_nonneg.mpr (radius_nonneg _))
  exact (sub_le_self _ zero_le_one).trans (he.ge.trans hb)

theorem Separated.first (h : Separated F) (b : Aim) (e n : ℕ) :
    succeeds b (F.pad e n) (firstOrder b (F.pad e n)) := by
  apply Nat.sInf_mem (s:={d | succeeds b (F.pad e n) d})
  obtain ⟨d,hd,he⟩ := h.pad_hit e n
  have hh := (hit_iff _ _).mpr ⟨hd,he⟩
  cases b
  · exact ⟨d,strict_to_near hh⟩
  · exact ⟨d,hh⟩

end BoundaryDomains.Effective
