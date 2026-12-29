import Theoretical.Inverse.SoftFields.RealificationCount

/-! # Strict spectral cuts have twice the multiplicity after realification -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {s : ℝ}

theorem realify_unitary (U : unitary (Square d)) :
    realify U.val ∈ unitary (Square (d+d)) := by
  have hu : (realify U.val)ᴴ * realify U.val = 1 := by
    rw [← realify_star,← realify_mul,← star_eq_conjTranspose,U.property.1,Payment.double_one]
  exact ⟨hu,mul_eq_one_comm.mp hu⟩

theorem doubled_count (A : Square d) (hs : 0 ≤ s) :
    badCount (realify A) s = badCount A s * 2 := by
  apply le_antisymm
  · obtain ⟨X,hx,hr⟩ := spectral_cut A hs
    have hn := (contractive realify realify_mul realify_star (A-X)).trans hx
    rw [map_sub] at hn
    exact (badCount_le_rank hn).trans ((realify_all_rank X).le.trans (Nat.mul_le_mul_right 2 hr))
  obtain ⟨U,hu⟩ := diagonalized A
  obtain ⟨L,hl,hp,hr⟩ := threshold_inverse _ _ hu hs
  obtain ⟨B,hb,hk⟩ := spectral_cut (realify A) hs
  let Y : unitary (Square (d+d)) := ⟨_,realify_unitary U⟩
  have hv : ‖realify (L*(A*U.val)) - realify L*(B*Y.val)‖ < 1 := by
    rw [realify_mul,realify_mul]
    change ‖realify L*(realify A*Y.val)-realify L*(B*Y.val)‖ < 1
    rw [← Matrix.mul_sub,← Matrix.sub_mul]
    apply (norm_mul_le _ _).trans_lt
    rw [CStarRing.norm_mul_coe_unitary]
    exact (mul_le_mul (contractive realify realify_mul realify_star L) hb
      (norm_nonneg _) (norm_nonneg _)).trans_lt hl
  have he := (map_projection realify realify_mul realify_star hp).rank_of_close hv
  rw [realify_rank hp,hr] at he
  exact he.trans ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans hk))

end BoundaryDomains.Program
