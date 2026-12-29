import Theoretical.Inverse.MatrixSlots.PackRules
import Theoretical.Inverse.Balance.Trim
import Theoretical.Foundations.Costs.SupportBasis

/-! # A partial isometry between comparable finite projections -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem transport_equally {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (he : P.rank = Q.rank) :
    ∃ X : Square d, Xᴴ*X = P ∧ Q*X=X := by
  obtain ⟨U,hu,ha⟩ := hp.basis
  have hb : ∃ V : Block ℂ d P.rank, Vᴴ*V=1 ∧ V*Vᴴ=Q := by
    rw [he]
    exact hq.basis
  obtain ⟨V,hv,hq'⟩ := hb
  refine ⟨V*Uᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc U,
      hv,Matrix.mul_one,ha]
  · rw [← hq',← Matrix.mul_assoc,Matrix.mul_assoc V,hv,Matrix.mul_one]

theorem transport_into {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (he : P.rank ≤ Q.rank) :
    ∃ X : Square d, Xᴴ*X=P ∧ Q*X=X := by
  obtain ⟨R,hr,hs,he'⟩ := Compiler.take_rank hq he
  obtain ⟨X,hx,hv⟩ := transport_equally hp hr he'.symm
  exact ⟨X,hx,by rw [← hv,← Matrix.mul_assoc,hs]⟩

end BoundaryDomains.RankRing
