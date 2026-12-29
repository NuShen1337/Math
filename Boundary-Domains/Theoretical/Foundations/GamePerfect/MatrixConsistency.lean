import Theoretical.Foundations.GamePerfect.MatrixCarrier

/-! # Consistent measurements restricted to the state range -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

variable {U : Block ℂ d k}

theorem compress_projector (hp : IsProjection P) (hs : U*Uᴴ*(P*U) = P*U) :
    IsProjection (Uᴴ*P*U) := by
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian,
      Matrix.mul_assoc]
  · rw [preserves_product hs,hp.idem]

theorem compress_rows (hM : Measurement M) (hu : Uᴴ*U = 1)
    (hs : ∀ x a, U*Uᴴ*(M x a*U) = M x a*U) :
    Measurement (fun x a => Uᴴ * M x a * U) := by
  constructor
  · intro x
    refine ⟨fun a => compress_projector ((hM.clique x).proj a) (hs x a),?_⟩
    intro a b hab
    rw [preserves_product (hs x b),(hM.clique x).orth _ _ hab,Matrix.mul_zero,Matrix.zero_mul]
  · intro x
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hM.full,Matrix.mul_one,hu]

theorem compress_reject (hu : Uᴴ*U = 1) (hb : T*B = U*Uᴴ)
    (hs : U*Uᴴ*(Q*U) = Q*U) (hq : Q*T = T*Qᵀ) (hz : P*T*Qᵀ = 0) :
    Uᴴ*P*U * (Uᴴ*Q*U) = 0 := by
  have hm : P*Q*T = 0 := by rw [Matrix.mul_assoc,hq,← Matrix.mul_assoc,hz]
  have hn : P*Q*U = 0 := by
    calc
      _ = P*Q*(T*(B*U)) := by rw [state_factor hu hb]
      _ = 0 := by rw [← Matrix.mul_assoc,hm,Matrix.zero_mul]
  rw [preserves_product hs,Matrix.mul_assoc,hn,Matrix.mul_zero]

end BoundaryDomains.Saturation
