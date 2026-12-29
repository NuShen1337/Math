import Paper.Foundations.Busy.WindowWitness
import Theoretical.Foundations.Busy.SizeSignal

/-! # From a near witness to the self-indexed base test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

variable {F : Samples} {e n d : ℕ}

theorem Separated.signal (h : Separated F) (ht : F.test e d) : Halt e := by
  obtain ⟨hd,hr⟩ := ht
  rw [F.base_score,radius] at hr
  push_cast at hr
  exact (h.witness e).base_signal hd hr

theorem Separated.transfer (h : Separated F) (hn : F.N e ≤ n) (he : Halt e)
    (hs : succeeds .near (F.pad e n) d) : F.test e d := by
  obtain ⟨hd,hr⟩ := hs
  rw [h.true_score,F.padded_score,F.pad_order hn] at hr
  simp only [Aim.slack,Aim.z,Rat.cast_one] at hr
  refine ⟨hd,?_⟩
  rw [F.base_score,radius]
  push_cast
  exact (h.witness e).remove_near he _ hd (Rat.cast_nonneg.mpr (radius_nonneg _))
    (h.rho hn) hr

theorem Separated.first_signal (h : Separated F) (hn : F.N e ≤ n) (he : Halt e) :
    F.test e (firstOrder .near (F.pad e n)) := by
  exact h.transfer hn he (h.first _ _ _)

theorem Separated.no_first (h : Separated F) (hn : ¬Halt e) :
    firstOrder .hit (F.pad e n) ≤ 1 := by
  have c := h.witness e
  have hb := c.base_hit_no hn (d:=1) (by decide)
  apply Nat.sInf_le (s:={d | succeeds .hit (F.pad e n) d})
  rw [Set.mem_ofPred_eq,hit_iff,h.true_score,F.padded_score]
  exact ⟨by decide,c.extend_hit _ (by decide) hb⟩

end BoundaryDomains.Effective
