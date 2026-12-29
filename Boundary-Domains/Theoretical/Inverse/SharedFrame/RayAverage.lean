import Theoretical.Inverse.SharedFrame.FrameLimit

/-! # The reference star controls the deviation of every axis from the mean -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] [Fintype J] {f : Frame I J} {X : Label I J → R}

theorem Frame.Valid.pair [Algebra ℂ R] (h : f.Valid X) (he : f.loss D X ≤ δ) (i j : I) :
    D.tr (axis X i) ≤ D.tr (axis X j) + 106*δ := by
  have ha : ∀ k, |D.tr (axis X f.root) - D.tr (axis X k)| ≤ 53*δ := by
    intro k
    by_cases hk : k=f.root
    · rw [hk,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) ((h.costs D).1.trans he)
    obtain ⟨r,hr,ht⟩ := f.cover k hk
    have hv := (h.panels he r).distance
    unfold first second at hv
    simpa only [f.base,hr,ht] using hv
  linarith [(abs_le.mp (ha i)).1,(abs_le.mp (ha j)).2]

theorem Frame.Valid.average [Algebra ℂ R] (h : f.Valid X) (he : f.loss D X ≤ δ)
    (hu : (Fintype.card I:ℝ)*x=1) (i : I) : |D.tr (axis X i)-x| ≤ 107*δ := by
  let N := (Fintype.card I : ℝ)
  have hn : 1 ≤ N := by
    let _ : Nonempty I := ⟨i⟩
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hp : 0 < N := by linarith
  have hl : N * (D.tr (axis X i)-106*δ) ≤ ∑ j, D.tr (axis X j) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,N] using
      sum_le_sum (s:=univ) fun j _ => sub_le_iff_le_add.mpr (h.pair he i j)
  have hr : ∑ j, D.tr (axis X j) ≤ N * (D.tr (axis X i)+106*δ) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,N] using
      sum_le_sum (s:=univ) fun j _ => h.pair he j i
  have hd := (h.costs D).1.trans he
  have hm : δ ≤ N*δ := le_mul_of_one_le_left hd hn
  have hk := (h.costs D).2.1.trans he
  have hf := h.family.cap D univ
  change N*x=1 at hu
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hp,le_of_mul_le_mul_left (by linarith) hp⟩

end BoundaryDomains.Free
