import Theoretical.Foundations.Busy.MemberRun
import Paper.Foundations.Busy.WindowWitness

/-! # Invariance of the resource family under arbitrary vertex permutations -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

variable {F : Samples} {n : ℕ} {T : Graph}

theorem Separated.member_graph (h : Separated F) (ht : F.member n T) :
    T.n = n ∧ T.G.Connected ∧ (∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
      (∀ z, 0 ≤ z → z ≤ (radius n : ℝ) → T.B z = T.A) := by
  have size := member_order ht
  obtain ⟨e,_,hn,⟨i⟩⟩ := ht
  have c := h.witness e
  refine ⟨size,i.connected_iff.mpr (h.connected e n),?_,?_⟩
  · obtain ⟨d,hd,he⟩ := h.pad_hit e n
    refine ⟨d,hd,?_⟩
    rw [same_strict i,Graph.S,optimum,same_scores i]
    exact he
  · intro z hz hw
    have le := mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 4*((baseSize (F.table e).G (F.m e):ℝ)+(↑(n-F.N e):ℝ)) by positivity)
    have eq : T.B z = (F.pad e n).B z := by
      simp only [Graph.B,envelope,spectrum,same_scores i]
    rw [eq,same_strict i,F.padded_value,h.true_score]
    exact (c.window _ hz (le.trans (h.rho hn))).1

theorem Separated.member_minimum (h : Separated F) (ht : F.member n T) (b : Aim) :
    IsLeast {d : ℕ | succeeds b T d} (firstOrder b T) := by
  obtain ⟨_,_,⟨d,hd,he⟩,_⟩ := h.member_graph ht
  have hit := (hit_iff T d).mpr ⟨hd,he⟩
  have ex : ∃ d : ℕ, succeeds b T d := by
    cases b
    · exact ⟨_,strict_to_near hit⟩
    · exact ⟨_,hit⟩
  exact ⟨Nat.sInf_mem ex,fun _ hy => Nat.sInf_le hy⟩

end BoundaryDomains.Effective
