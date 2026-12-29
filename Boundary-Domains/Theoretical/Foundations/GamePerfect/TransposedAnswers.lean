import Statement.Foundations.GamePerfect.VectorLoss
import Theoretical.Foundations.GameLoss.PartialEnergy

/-! # The second measurement on a maximally entangled state -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem transpose_projection (hp : IsProjection P) : IsProjection Pᵀ := by
  constructor
  · exact congrArg Matrix.transpose hp.hermitian
  · rw [← transpose_mul,hp.idem]

theorem Measurement.transposed (hm : Measurement M) :
    Measurement (fun x a => (M x a)ᵀ) := by
  constructor
  · intro x
    refine ⟨fun a => transpose_projection ((hm.clique x).proj a),?_⟩
    intro a b hab
    rw [← transpose_mul,(hm.clique x).orth _ _ hab.symm,transpose_zero]
  · intro x
    rw [← transpose_sum,hm.full,transpose_one]

theorem maximal_cost (G : Arena m n) (hm : Measurement M)
    (x y : Fin m) (a b : Fin n) :
    G.amplitude M (fun i j => (M i j)ᵀ) 1 x y a b = G.cost M x y a b := by
  rw [Arena.amplitude,Arena.cost,Matrix.mul_one,transpose_transpose,
    overlap ((hm.clique x).proj a) ((hm.clique y).proj b),pair_as_trace ((hm.clique x).proj a)]

end BoundaryDomains.Saturation
