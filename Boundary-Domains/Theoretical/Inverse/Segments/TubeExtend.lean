import Theoretical.Inverse.Segments.PathTrack

/-! # Copying a projection and its complement on alternating sites -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem fill_rank (hp : IsProjection P) (n : ℕ) :
    totalRank (fillPath n P) = P.rank + n*d := by
  rw [← mass_end,mass]
  have hr : ∀ j : Fin n, (fillPath n P (left j)).rank + (fillPath n P (right j)).rank = d :=
    fun _ => Residual.complement_rank hp
  simp only [hr,filter_true_of_mem (fun i _ => (i : Fin n).isLt),sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  rfl

theorem fill_fits (hp : IsProjection P) (hf : Entries F P) (hz : 0 ≤ z) (n : ℕ) :
    Fits F (chain n).Adj z (fillPath n P) := by
  constructor
  · rintro (i|i)
    · exact hp
    exact Residual.complement hp
  · rintro (i|i)
    · exact hf
    exact (Entries.one F).sub hf
  · rintro (i|i) (j|j) h
    · change _ ∨ _ at h
      simp only [mark] at h
      omega
    · change ‖P * (1-P)‖ ≤ z
      rw [mul_sub,Matrix.mul_one,hp.idem,sub_self,norm_zero]
      exact hz
    · change ‖(1-P) * P‖ ≤ z
      rw [sub_mul,Matrix.one_mul,hp.idem,sub_self,norm_zero]
      exact hz
    · change _ ∨ _ at h
      simp only [mark] at h
      omega

end BoundaryDomains.Cubic
