import Theoretical.Bounds.ExactTests.ExactGram
import Theoretical.Bounds.ChargedPacking.InjImage
import Theoretical.Bounds.MetricCuts.CutScore

/-! # The image of the corrected form is a strict packing -/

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

variable {W : Frames ℂ d r}

theorem strict_image (hx : 0 ≤ X) (he : ∀ i j, E i j → (W i)ᴴ*X*W j = 0) :
    ∃ Q : Table V X.rank, Fits .complex E 0 Q ∧ ∀ i, (X*W i).rank ≤ (Q i).rank := by
  obtain ⟨A,ha⟩ := Reduction.rank_factor hx.posSemidef
  choose Q D hp hf _ _ hg hr using fun i => range_matrix (F:=.complex) (A:=Aᴴ*W i)
    (by intro a b; simp [Coeff.admits])
  refine ⟨Q,⟨hp,hf,fun i j hij => ?_⟩,fun i => ?_⟩
  · have hv : (Aᴴ*W i)ᴴ*(Aᴴ*W j) = 0 := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,
        ← Matrix.mul_assoc,Matrix.mul_assoc _ A Aᴴ,← ha,he i j hij]
    rw [← (hp i).hermitian,← hg i,← hg j,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (Aᴴ*W i)ᴴ,hv,Matrix.mul_zero,Matrix.zero_mul,norm_zero]
  rw [hr]
  have h : X*W i = A*(Aᴴ*W i) := by rw [← Matrix.mul_assoc,← ha]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

theorem image_cost [Fintype V] (hx : 0 ≤ X) (he : ∀ i j, E i j → (W i)ᴴ*X*W j = 0)
    (hc : ∀ m, 0 < m → m ≤ d → optimum .complex E m 0 ≤ s) :
    (∑ i, ((X*W i).rank:ℝ)) ≤ s * X.rank := by
  obtain ⟨Q,hq,hr⟩ := strict_image hx he
  have h := Flow.count_cut (r:=fun i => (Q i).rank) hq (fun _ => rfl)
    (fun h => hc _ h (by simpa using X.rank_le_card_height))
  exact (Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (hr i)).trans h

end BoundaryDomains.Bounds.Budget
