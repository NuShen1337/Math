import Theoretical.Bounds.FrameRounding.EntryPerturb

/-! # A rational projection from the approximate frame, with a denominator certificate -/

noncomputable section
namespace BoundaryDomains.Bounds.ApproximateFrame

open Matrix Finset GridCost
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r N : ℕ} {A B : Block ℂ d r} {P : Square d} {h z : ℝ}

theorem certified_plane (hpos : 0 < h) (ht : h ≤ 1)
    (hn : 0 < N) (hN : 16*(d:ℝ) ≤ N*h) (hp : IsProjection P)
    {A B : Block ℂ d P.rank} (ha : Aᴴ*A = 1) (hv : A*Aᴴ = P)
    (hB : Entries .real B) (he : ∀ i j, ‖A i j-B i j‖ ≤ 1/(4*(N:ℝ))) :
    let Q := columnProjection (integral (rounded N B))
    IsProjection Q ∧ Entries .rational Q ∧ Q.rank = P.rank ∧ ‖P-Q‖ ≤ h/8 ∧
      ∃ b : ℕ, 0 < b ∧ b ≤ (2*N)^(2*P.rank) ∧
        ∀ i j, ∃ a : ℤ, (b:ℂ)*Q i j = (a:ℂ) := by
  have hr : P.rank ≤ d := (rank_le_card_height P).trans_eq (Fintype.card_fin _)
  have hg := rounded_frame hr hB hn hN he
  let W := rounded N B
  have hu := integral_injective ha (hg.trans (by linarith : 3*h/64 ≤ 1/2))
  have hx : ‖integral W‖ ≤ 2*(N:ℝ) := by
    have hh := norm_sub_le A (A-(N:ℂ)⁻¹ • integral W)
    rw [sub_sub_cancel,norm_smul,norm_inv,Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ))] at hh
    rw [mul_comm (2:ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by unfold W; linarith [Bounds.ortho_norm ha]) (Nat.cast_nonneg _))
  have hy := normalized_distance ha hv hp hn hg (by linarith) hu
  exact ⟨columnProjection_proj _ hu,Coeff.projected (integral_field W),
    (columnProjection_rank _ hu).trans (Fintype.card_fin _),hy.trans (by linarith),
    clear_grid W hu hx⟩

end BoundaryDomains.Bounds.ApproximateFrame
