import Theoretical.Bounds.ComplexInertia.RealPair

/-! # Positive spectral vectors split into two real positive spectral vectors -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap Complex
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable [InnerProductSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
variable {S : Submodule ℝ Z} {A : Z →ₗ[ℝ] Z} {B : Z →ₗ[ℂ] Z}

omit [IsScalarTower ℝ ℂ Z] [InnerProductSpace ℂ Z] in
theorem positive_supported (ha : ∀ z, A z ∈ S) : positive A ≤ S := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,ha',hz⟩
  have hv := S.smul_mem a⁻¹ (ha z)
  rwa [hz,inv_smul_smul₀ ha'.ne'] at hv

theorem positive_real_le (ha : ∀ z, A z ∈ S) (he : ∀ z ∈ S, B z = A z) :
    positive A ≤ (complexPositive B).restrictScalars ℝ := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,ha',hz⟩
  have hv : z ∈ S := positive_supported ha
    (Submodule.subset_span (show z ∈ {z | ∃ t : ℝ, 0 < t ∧ A z = t • z} from ⟨a,ha',hz⟩))
  change z ∈ complexPositive B
  exact Submodule.subset_span ⟨a,ha',by rw [he z hv,hz,real_scalar]⟩

theorem positive_pair (hs : ∀ x ∈ S, ∀ y ∈ S, ⟪x,y⟫_ℂ = (⟪x,y⟫_ℝ:ℂ))
    (ha : ∀ z, A z ∈ S) (he : ∀ z ∈ S, B z = A z)
    (hb : ∀ w, ∃ x ∈ S, ∃ y ∈ S, B w = x + I • y)
    {w : Z} (hw : w ∈ complexPositive B) :
    ∃ x ∈ positive A, ∃ y ∈ positive A, w = x + I • y := by
  unfold complexPositive at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha',hz⟩ := hz
    obtain ⟨x,hx,y,hy,ht⟩ := hb z
    have hv : z = a⁻¹ • x + I • a⁻¹ • y := by
      rw [hz,real_scalar] at ht
      rw [smul_comm I,← smul_add,← ht,inv_smul_smul₀ ha'.ne']
    have hp := S.smul_mem a⁻¹ hx
    have hq := S.smul_mem a⁻¹ hy
    rw [hv,map_add,map_smul B I,he _ hp,he _ hq,real_scalar,smul_add,
      smul_comm a I] at hz
    obtain ⟨hx',hy'⟩ := pair_unique hs (ha _) (ha _) (S.smul_mem a hp)
      (S.smul_mem a hq) hz
    exact ⟨_,Submodule.subset_span ⟨a,ha',hx'⟩,_,Submodule.subset_span ⟨a,ha',hy'⟩,hv⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add z z' _ _ iz iz' =>
    obtain ⟨x,hx,y,hy,rfl⟩ := iz
    obtain ⟨u,hu,v,hv,rfl⟩ := iz'
    exact ⟨x+u,Submodule.add_mem _ hx hu,y+v,Submodule.add_mem _ hy hv,by rw [smul_add]; abel⟩
  | smul c z _ iz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := iz
    let K := positive A
    exact ⟨_,K.sub_mem (K.smul_mem c.re hx) (K.smul_mem c.im hy),
      _,K.add_mem (K.smul_mem c.im hx) (K.smul_mem c.re hy),pair_scalar c x y⟩

end BoundaryDomains.Bounds.Inertia
