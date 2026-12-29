import Theoretical.Foundations.BusyScales.GraphSizeShift
import Paper.Foundations.Busy.BaseCheck
import Theoretical.Foundations.Busy.BusyInstances

/-! # An output program bounds the strict hitting dimension -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest Saturation

variable {F : Samples} {e n d : ℕ}

theorem strict_target (F : Samples) (c e d : ℕ) :
    F.strictTarget (Nat.pair c e,d) ↔
      0 < d ∧ 8*(F.m e : ℝ) ≤ (F.core e).S d 0 := by
  simp only [Samples.strictTarget,query,Nat.unpair_pair,le_refl,true_and]
  push_cast
  exact Iff.rfl

theorem Separated.strict_halts (h : Separated F) (c : ℕ) (he : Halt e) :
    ∃ d, F.strictTarget (Nat.pair c e,d) := by
  obtain ⟨d,hd,eq⟩ := (h.witness e).base_hit
  refine ⟨d,(strict_target _ _ _ _).mpr ⟨hd,?_⟩⟩
  rw [F.base_score,eq]
  simp only [capValue,he,↓reduceIte,le_refl]

theorem Separated.strict_works (h : Separated F) (he : Halt e)
    (hd : 0 < d) (ht : 8*(F.m e : ℝ) ≤ (F.core e).S d 0) :
    firstOrder .hit (F.pad e n) ≤ d := by
  apply Nat.sInf_le (s:={d | succeeds .hit (F.pad e n) d})
  change succeeds .hit (F.pad e n) d
  refine ⟨hd,?_⟩
  simp only [Aim.slack,Aim.z,Rat.cast_zero,sub_zero,h.true_score,capValue,he,↓reduceIte]
  rw [F.base_score] at ht
  rw [F.padded_score]
  exact ht.trans (extend_padding _ _ _ _ le_rfl)

theorem Separated.upper_change (h : Separated F) (q : Computes Zero query) :
    ∃ v, Run Zero v ∧ ∀ n, F.D .hit n ≤ BB (paddingScale v n) := by
  obtain ⟨c,hc⟩ := search_time (h.toUniform.strict_run q)
  refine ⟨searchLength c, search_length_run _,fun n => ?_⟩
  apply maximum_bound (le_max_left _ _)
  intro e he _
  by_cases hh : Halt e
  · obtain ⟨d,ht,hq⟩ := hc e (h.strict_halts c hh)
    obtain ⟨hd,hs⟩ := (strict_target _ _ _ _).mp hq
    exact (h.strict_works hh hd hs).trans (ht.le.trans
      (elapsed_le_BB (short_invocation he)))
  · exact (h.no_first hh).trans (le_max_left _ _)

end BoundaryDomains.Effective
