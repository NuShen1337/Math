import Theoretical.Inverse.Estimates.GaugeSum

/-! # The sum of the eleven block Grams fixes the length of the root -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical MatrixOrder

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

open Forms

variable {V : Fin 11 → Square n} {S : Finset (Fin 11)} {U : Fin 11 → Frame n}

theorem block_contraction (hv : ∑ a, (V a)ᴴ*V a = 1) (i : Fin 11) :
    ‖V i‖ ≤ 1 := by
  have hn (i) : 0 ≤ (V i)ᴴ*V i := (posSemidef_conjTranspose_mul_self _).nonneg
  have h := Finset.single_le_sum (f := fun i => (V i)ᴴ*V i)
    (fun i _ => hn i) (Finset.mem_univ i)
  rw [hv] at h
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg h (hn i)
  rw [l2_opNorm_conjTranspose_mul_self] at he
  nlinarith [(projection_one n).norm_le_one]

theorem column_cost (hv : ∑ a, (V a)ᴴ*V a = 1) (i : Fin 11)
    (h : ∀ a, Estimate g n z δ L (V a - if a ∈ S then (U a).val * V i else 0))
    (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hL : 0 ≤ L) :
    Estimate g n z δ (22*L)
      ((((Real.sqrt S.card:ℝ):ℂ) • V i)ᴴ * (((Real.sqrt S.card:ℝ):ℂ) • V i) - 1) := by
  let T := fun a => if a ∈ S then (U a).val * V i else 0
  have ht (a) : ‖T a‖ ≤ 1 := by
    unfold T
    split
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (block_contraction hv i)).trans (unitary_bound _))
    · simp
  have hc (a : Fin 11) : Estimate g n z δ (L+L) ((T a)ᴴ*T a - (V a)ᴴ*V a) := by
    have he : Estimate g n z δ L (T a - V a) := (h a).rev hδ hz hL
    have he' := he.adjoint
    rw [conjTranspose_sub] at he'
    exact he'.change_product he (ht a)
      (by rw [l2_opNorm_conjTranspose];exact block_contraction hv a) hδ hL hL
  have hh := uniform_sum Finset.univ (fun a _ => hc a) hδ (add_nonneg hL hL)
  have he (a) : (T a)ᴴ*T a = if a ∈ S then (V i)ᴴ*V i else 0 := by
    unfold T
    split
    · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (U a).valᴴ,
        frame_cancel,Matrix.mul_one]
    · simp
  simp only [Finset.sum_sub_distrib,hv,he,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hh
  rw [show ((11:ℕ):ℝ)*(L+L) = 22*L by norm_num;ring] at hh
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star ((Real.sqrt S.card:ℝ):ℂ) * ((Real.sqrt S.card:ℝ):ℂ) = (S.card:ℂ) := by
    simp [← Complex.ofReal_mul,Real.mul_self_sqrt]
  rwa [hs,Nat.cast_smul_eq_nsmul]

end BoundaryDomains.Gauge
