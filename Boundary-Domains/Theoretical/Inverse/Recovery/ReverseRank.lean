import Theoretical.Inverse.Recovery.HighDirections
import Theoretical.Inverse.Recovery.Trimming

/-! # Counting the high singular directions by comparison with the complementary projection -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

theorem overlap_rank {B : Block ℂ d m} {H : Square d}
    (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (hh : IsProjection H)
    (h₁ : ‖(1-plane A)*H‖ ≤ z) (h₂ : ‖plane B*H‖ ≤ z) (hz : z ≤ 1/4) :
    H.rank + badCount (Bᴴ*A) (4*z) ≤ m := by
  have hn := (norm_nonneg _).trans h₁
  obtain ⟨L,hl,hp,hr⟩ := high_directions (Bᴴ*A) (by positivity : 0 ≤ 4*z)
  let Q := L * (Bᴴ*A)
  have hs : ‖A*(Q*(Aᴴ*H))‖ < 1/2 := by
    apply (l2_opNorm_mul _ _).trans_lt
    apply (mul_le_of_le_one_left (norm_nonneg _) (frame_contraction ha)).trans_lt
    unfold Q
    rw [Matrix.mul_assoc L]
    apply (l2_opNorm_mul _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (two_leaks hb h₁ h₂) (norm_nonneg L)).trans_lt
    linarith
  have he : ‖H - A * (1-Q) * (Aᴴ*H)‖ < 1 := by
    have hv : H - A * (1-Q) * (Aᴴ*H) = (1-plane A)*H + A*(Q*(Aᴴ*H)) := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,
        plane,Matrix.mul_assoc A Aᴴ,Matrix.mul_assoc A Q]
      abel
    rw [hv]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hd : H.rank ≤ (1-Q).rank :=
    (hh.rank_of_close he).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have hm := Residual.complement_rank hp
  rw [← hr,add_comm]
  exact (Nat.add_le_add_left hd _).trans_eq hm

theorem separated_count {B : Block ℂ d m} {X : Square d}
    (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (hx : IsProjection X)
    (hz : 0 ≤ z) (ht : (k:ℝ)*z ≤ 1/4) (n : ℕ)
    (hc : Near (localAllowance .split d z hz n) k ((1-plane A)*X) 0)
    (hs : Near (localAllowance .split d z hz n) k (plane B*X) 0) :
    X.rank + badCount (Bᴴ*A) (4*(k*z)) ≤ m + 2*k*n := by
  obtain ⟨H,hh,hl,h₁,h₂⟩ := separated hx hz n hc hs
  have hm := overlap_rank ha hb hh h₁ h₂ ht
  omega

end BoundaryDomains.Compiler
