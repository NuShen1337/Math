import Theoretical.Inverse.Comparison.SupportUpper

/-! # Right support determined by its annihilator -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Fintype J] {X : Matrix I J R} {P Q : Matrix J J R}

theorem Supports.absorb (hp : Supports X P) (hq : X*Q=X) : P*Q=P := by
  have hv : X*(1-Q)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hq,sub_self]
  have hu := hp.2.2 _ hv
  rw [Matrix.mul_sub,Matrix.mul_one] at hu
  exact (sub_eq_zero.mp hu).symm

theorem Supports.unique (hp : Supports X P) (hq : Supports X Q) : P=Q := by
  have h := congrArg Matrix.conjTranspose (hq.absorb hp.2.1)
  rwa [conjTranspose_mul,hp.1.1,hq.1.1,hp.absorb hq.2.1] at h

end BoundaryDomains.RankRing
