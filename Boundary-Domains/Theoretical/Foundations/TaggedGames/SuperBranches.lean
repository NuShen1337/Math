import Statement.Foundations.TaggedGames.RepeatedTests
import Theoretical.Foundations.TaggedGames.TaggedLoss

/-! # From finite tracial strategies to one uniform error decrease -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem mixedPlay.block (h : mixedPlay G t) : oracularPlay G t := by
  obtain ⟨k,D,M,w,hd,hm,hc,hw,hs,hl⟩ := h
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hs
  have : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero hk⟩⟩
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun j => G.loss (M j)) univ_nonempty
  refine ⟨D i,hd i,M i,hm i,hc i,le_trans ?_ hl⟩
  have h := sum_le_sum (s := univ) fun j hj =>
    mul_le_mul_of_nonneg_left (hmin j hj) (hw j)
  rwa [← sum_mul,hs,one_mul] at h

theorem CodedStages.true_prefix {f : ℕ × ℕ →. ℕ} {e : ℕ}
    (h : CodedStages G f e) (hy : ∀ i, (f (e,i)).Dom) : tailStep G := by
  obtain ⟨κ,L,U,V,⟨T⟩,ht,hb,_,hc,_⟩ := h
  refine ⟨L,fun t _ _ _ hl δ hδ => ?_⟩
  have first (i : ℕ) : oracularPlay (U.arena i) δ :=
    (hb i (hy _) δ hδ).block
  have second (i : ℕ) : oracularPlay (V.arena i) (t/2+δ) := by
    obtain ⟨d,hd,M,hm,hc',hl'⟩ := hl i
    exact (hc i d hd M hm hc' δ hδ).block.mono (by linarith)
  exact ⟨T.play (first 0) (second 0),fun i =>
    (ht i).elim fun S => S.play (first (i+1)) (second (i+1))⟩

theorem CodedStages.false_prefix {f : ℕ × ℕ →. ℕ} {e : ℕ}
    (h : CodedStages G f e) (hn : ∀ κ, ∃ i, ¬(f (e,κ+i)).Dom) : ∃ ε, 0 < ε ∧ G.sound ε := by
  obtain ⟨κ,L,U,V,_,_,_,hb,_,hc⟩ := h
  obtain ⟨i,hi⟩ := hn κ
  exact hc ⟨i,hb i hi⟩

end BoundaryDomains.Effective
