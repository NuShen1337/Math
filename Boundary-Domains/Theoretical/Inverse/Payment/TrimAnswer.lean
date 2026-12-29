import Theoretical.Inverse.Payment.WeightedCut
import Theoretical.Inverse.Payment.AtOne

/-! # Trimming a label once for all the edges entering it -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem Closed.trim_one (hc : Closed D L) {f : I → R} (h : Cells P f)
    (hf : ∀ i, f i ∈ L) (e : Finset (I × I)) (j : I) :
    ∃ Q ∈ L, IsStarProjection Q ∧ P*Q=Q ∧ f j*Q=Q ∧
      (∀ a ∈ e, a.2=j → f a.1*Q=0) ∧
      D.rk (f j) ≤ D.tr Q+D.rk (f j-f j*f j)+
        ∑ a ∈ e.filter (fun a => a.2=j), D.rk (f a.1*f a.2) := by
  obtain ⟨T,ht,hT,h₀,h₁,h₂⟩ := hc.at_one (hf j) (h.fixed j)
  let s := e.filter (fun a => a.2=j)
  obtain ⟨Q,hq,hQ,h₃,h₄,h₅⟩ := hc.all_cuts hT ht s (fun a => f a.1) (fun _ => hf _)
  refine ⟨Q,hq,hQ,nest h₀ h₃,nest h₁ h₃,fun a ha hj => h₄ a (mem_filter.mpr ⟨ha,hj⟩),?_⟩
  have he : ∑ a ∈ s, D.rk (f a.1*T) ≤ ∑ a ∈ s, D.rk (f a.1*f a.2) := by
    refine sum_le_sum (fun a ha => ?_)
    have hu := D.rank_right (f a.1*f a.2) T
    rw [mul_assoc,(mem_filter.mp ha).2,h₁] at hu
    rw [(mem_filter.mp ha).2]
    exact hu
  change _ ≤ _ + ∑ a ∈ s, D.rk (f a.1*f a.2)
  linarith

end BoundaryDomains.Payment
