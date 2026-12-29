import Theoretical.Foundations.Costs.SupportBasis
import Theoretical.Foundations.Corners.ResidualVertex
import Statement.Inverse.Programs.ProgramData

/-! # A partial isometry between any two pieces of equal rank -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem equivalent_ranges {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (he : P.rank=Q.rank) :
    ∃ A : Square d, Aᴴ*A=P ∧ A*Aᴴ=Q ∧ A*P=A ∧ Q*A=A := by
  obtain ⟨U,hu,hr⟩ := hp.basis
  have h : ∃ V : Block ℂ d P.rank, Vᴴ*V=1 ∧ V*Vᴴ=Q := by rw [he]; exact hq.basis
  obtain ⟨V,hv,hs⟩ := h
  refine ⟨V*Uᴴ,?_,?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc U,
      hv,Matrix.mul_one,hr]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc V,
      hu,Matrix.mul_one,hs]
  · exact (congrArg (fun M : Square d => V*Uᴴ*M) hr.symm).trans
      (by rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul])
  · rw [← hs,← Matrix.mul_assoc,Matrix.mul_assoc V,hv,Matrix.mul_one]

end BoundaryDomains.Minimum
