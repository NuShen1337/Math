import Statement.Foundations.Reader.ReaderData
import Theoretical.Foundations.Costs.SupportBasis

/-! # Partial isometries between two specified axes -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem AxisMap.adjoint (h : AxisMap P Q U) : AxisMap Q P Uᴴ := by
  constructor
  · rw [conjTranspose_conjTranspose,h.target]
  · rw [conjTranspose_conjTranspose,h.source]
  · have h' := congrArg Matrix.conjTranspose h.left
    have hq : Qᴴ = Q := by
      rw [← h.target,conjTranspose_mul,conjTranspose_conjTranspose]
    rwa [conjTranspose_mul,hq] at h'
  · have h' := congrArg Matrix.conjTranspose h.right
    have hp : Pᴴ = P := by rw [← h.source,conjTranspose_mul,conjTranspose_conjTranspose]
    rwa [conjTranspose_mul,hp] at h'

theorem AxisMap.ranks (h : AxisMap P Q U) : P.rank = Q.rank := by
  rw [← h.source,← h.target,rank_conjTranspose_mul_self,rank_self_mul_conjTranspose]

theorem map_of_exchange (hp : IsProjection P) (hp' : P*K = P) (hq : Q*K = Q)
    (he : Aᴴ = A) (ha : A*A = K) (hs : A*P = Q*A) : AxisMap P Q (A*P) := by
  have ht : A*P*A = Q := by rw [hs,Matrix.mul_assoc,ha,hq]
  constructor
  · rw [conjTranspose_mul,he,hp.hermitian,← Matrix.mul_assoc,Matrix.mul_assoc P A A,ha,
      hp',hp.idem]
  · rw [conjTranspose_mul,he,hp.hermitian,← Matrix.mul_assoc,Matrix.mul_assoc A P P,hp.idem,ht]
  · rw [Matrix.mul_assoc,hp.idem]
  · rw [← Matrix.mul_assoc,← hs,Matrix.mul_assoc,hp.idem]

theorem AxisMap.swap (hu : AxisMap P Q U)
    (he : Aᴴ = A) (hs : A*P = Q*A) (hv : A*P = U) :
    A*(P+Q) = U + Uᴴ := by
  have hq : Qᴴ = Q := by rw [← hu.target,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Matrix.mul_add,hv,← hv,hs,conjTranspose_mul,he,hq]

end BoundaryDomains.Reader
