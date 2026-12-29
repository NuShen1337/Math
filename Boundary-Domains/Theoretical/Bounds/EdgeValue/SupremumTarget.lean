import Theoretical.Bounds.EdgeValue.RationalTarget

/-! # Supremum of the truncated differences -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem target_sup (hx : 0 < x) (hy : x ≤ y) (R : Set ℝ)
    (he : ∀ v ∈ R, ∃ K, K ≤ y ∧ v = max 0 (K-x))
    (hf : ∀ b k : ℕ, 0 < b → 0 < k → (k:ℝ)/b ≤ y → max 0 ((k:ℝ)/b-x) ∈ R) :
    sSup R = y-x := by
  obtain ⟨b,k,hb,hk,_,hu⟩ := positive_ratio le_rfl (hx.trans_le hy)
  have hn : R.Nonempty := ⟨_,hf b k hb hk hu.le⟩
  apply IsLUB.csSup_eq _ hn
  constructor
  · intro v hv
    obtain ⟨K,hK,rfl⟩ := he v hv
    exact max_le (sub_nonneg.mpr hy) (sub_le_sub_right hK _)
  · intro z hz
    have hz' : 0 ≤ z := (le_max_left _ _).trans (hz (hf b k hb hk hu.le))
    by_contra! hlt
    obtain ⟨d,m,hd,hm,ha,hc⟩ := positive_ratio (add_nonneg hz' hx.le) (show z+x<y by linarith)
    have hq : (m:ℝ)/d-x ≤ z := (le_max_right _ _).trans (hz (hf d m hd hm hc.le))
    linarith

end BoundaryDomains.Bounds.Capacity
