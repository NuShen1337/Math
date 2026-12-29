import Theoretical.Inverse.Allocation.FillPartition

/-! # Writing all slots of one edge system at the same tolerance -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem fill_fibers [Fintype W] (M : V → W → ℕ)
    {P : Table V d} (hp : Fits .complex G z P) (hz : 0 ≤ z)
    (hc : ∀ v, ∑ w, M v w ≤ (P v).rank) :
    ∃ A : Table (V × W) d, Fits .complex (fiber G W) z A ∧
      ∀ v w, (A (v,w)).rank = M v w := by
  choose X hx he using fun v => allocate_range (hp.proj v) (M v) (hc v)
  refine ⟨fun p => X p.1 p.2,⟨fun p => (hx _ _).1,fun _ _ _ => trivial,?_⟩,
    fun v w => (hx v w).2.2⟩
  rintro ⟨v,i⟩ ⟨u,j⟩ (h|⟨h,hn⟩)
  · exact (subspace_bound (hp.proj v) (hx v i).1 (hx u j).1
      (hx v i).2.1 (hx u j).2.1).trans (hp.edge _ _ h)
  · change v = u at h
    subst u
    change ‖X v i * X v j‖ ≤ z
    rw [he v i j hn,norm_zero]
    exact hz

end BoundaryDomains.Minimum
