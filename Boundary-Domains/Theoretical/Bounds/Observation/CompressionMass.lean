import Theoretical.Bounds.Observation.InitialRank
import Theoretical.Bounds.Weights.GramLower
import Theoretical.Foundations.Tables.Optimality

/-! # Compression to the initial span preserves ranks and all exact edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem lift_multiply (hi : Uᴴ*U = 1) (A B : Square n) :
    sandwich U A * sandwich U B = sandwich U (A*B) := by
  change U*A*Uᴴ*(U*B*Uᴴ) = U*(A*B)*Uᴴ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U*A) Uᴴ U,
    hi,Matrix.mul_one,Matrix.mul_assoc U]

theorem lift_rank (hi : Uᴴ*U = 1) (A : Square n) : (sandwich U A).rank = A.rank := by
  have he : Uᴴ * (sandwich U A) * U = A := by
    change Uᴴ*(U*A*Uᴴ)*U = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,
      Matrix.mul_assoc,hi,Matrix.mul_one]
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have h := (Matrix.rank_mul_le_left (Uᴴ*sandwich U A) U).trans (Matrix.rank_mul_le_right _ _)
  rwa [he] at h

theorem lift_mass (U : Block ℂ d n) (A : Table V n) :
    mass (fun i => sandwich U (A i)) = sandwich U (mass A) := by
  rw [mass,mass,map_sum]

theorem compress_start (hp : Fits .complex E 0 P) :
    ∃ (n : ℕ) (U : Block ℂ d n) (B : Table V n), Uᴴ*U = 1 ∧
      Fits .complex E 0 B ∧ (mass B).rank = n ∧
      (fun i => sandwich U (B i)) = P ∧ totalRank B = totalRank P ∧ n ≤ d := by
  obtain ⟨U,_,hi,_,he⟩ := image_basis (mass P)
  have hs := range_mass hp.proj (frame_projection hi).1 he
  let B := fun i => Uᴴ*P i*U
  have hh (i : V) : sandwich U (B i) = P i := by
    have hr := (frame_projection hi).1.reverse (hp.proj i) (hs i)
    change U*(Uᴴ*P i*U)*Uᴴ=P i
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hs,Matrix.mul_assoc,hr]
  have hv : (fun i => sandwich U (B i)) = P := funext hh
  refine ⟨_,U,B,hi,⟨fun i => ?_,by intros; simp [Coeff.admits],fun i j hij => ?_⟩,
    ?_,hv,?_,by simpa using (mass P).rank_le_card_height⟩
  · constructor
    · exact compress_hermitian U (hp.proj i).hermitian
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ*P i) U Uᴴ,
      Matrix.mul_assoc _ (U*Uᴴ) (P i),hs,Matrix.mul_assoc Uᴴ (P i) (P i),(hp.proj i).idem]
  · have hz := norm_le_zero_iff.mp (hp.edge i j hij)
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ*P i) U Uᴴ,
      Matrix.mul_assoc _ (U*Uᴴ) (P j),hs,Matrix.mul_assoc Uᴴ (P i) (P j),
      hz,Matrix.mul_zero,Matrix.zero_mul,norm_zero]
  · have h := congrArg (fun Q => (mass Q).rank) hv
    change (mass (fun i => sandwich U (B i))).rank = _ at h
    rwa [lift_mass,lift_rank hi] at h
  exact Finset.sum_congr rfl fun i _ => (lift_rank hi (B i)).symm.trans
    (congrArg Matrix.rank (hh i))

end BoundaryDomains.Bounds.Budget
