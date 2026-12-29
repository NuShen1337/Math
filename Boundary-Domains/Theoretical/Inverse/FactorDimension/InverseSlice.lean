import Theoretical.Inverse.FactorDimension.FactorTrace

/-! # The trace of a left quotient projection is bounded by the left support -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable [Algebra ℂ R] {τ : R → ℂ}

theorem slice_le (h : Tracial.FiniteFactor τ) (hc : RankRing.SupportCuts τ)
    (hp : IsStarProjection Q) (hx : Q*X=X) (hy : IsStarProjection (Y*X)) :
    (τ (Y*X)).re ≤ (τ Q).re := by
  let W := X*(Y*X)
  let L := Y*Q
  have hl : L*W=Y*X := by unfold W L; rw [← mul_assoc,mul_assoc Y,hx,sq hy]
  have hw : W*(L*W)=W := by rw [hl]; unfold W; rw [mul_assoc,sq hy]
  have he : W*L*(W*L)=W*L := by rw [← mul_assoc,mul_assoc W,hw]
  have hf : Q*(W*L)=W*L := by unfold W; rw [← mul_assoc Q W L,← mul_assoc Q X,hx]
  have hg : W*L*Q=W*L := by unfold L; rw [mul_assoc W (Y*Q) Q,mul_assoc Y Q Q,sq hp]
  have ht := proj_le h hc hp he hf hg
  rwa [h.cyclic,hl] at ht

theorem CutAt.le (h : Tracial.FiniteFactor τ) (hc : RankRing.SupportCuts τ)
    (hp : CutAt τ X P) (hq : CutAt τ (star X) Q) :
    (τ P).re ≤ (τ Q).re := by
  have hn : Q*X=X := by
    simpa only [star_mul,star_star,sa hq.proj] using congrArg star hq.fixed
  by_contra! e
  obtain ⟨Y,hy,ht⟩ := hp.approx _ (sub_pos.mpr e)
  linarith [slice_le h hc hq.proj hn hy]

theorem CutAt.same_trace (h : Tracial.FiniteFactor τ) (hc : RankRing.SupportCuts τ)
    (hp : CutAt τ X P) (hq : CutAt τ (star X) Q) :
    (τ Q).re = (τ P).re := by
  exact le_antisymm (hq.le h hc (by rwa [star_star])) (hp.le h hc hq)

end BoundaryDomains.Free
