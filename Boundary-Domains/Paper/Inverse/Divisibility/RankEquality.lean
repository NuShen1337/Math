import Paper.Inverse.Recovery.SharpRecovery

/-! # Full score forces all the data ranks before extracting any program -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

variable {L : J → Row V} {P : Table (Node L) (11*m)} {X : Table J (11*m)}

theorem full_data (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/2^102) (hm : 0 < m)
    (hs : (quota L (2^240):ℝ) ≤ score (Sum.elim P X ∘ sharpName L (2^240))) :
    ∀ j, (X j).rank = m := by
  rw [score,le_div_iff₀ (by positivity)] at hs
  have he : quota L (2^240)*(11*m) ≤ totalRank (Sum.elim P X ∘ sharpName L (2^240)) :=
    by exact_mod_cast hs
  obtain ⟨_,hl⟩ := sharp_remainder h hz ht (B:=2^240) (by decide)
  have ht' := hl.trans he
  have h₀ : totalLoss L P = 0 := by
    by_contra hn
    have hg := Nat.mul_pos (show 0 < 2^240-11*2^53 by decide) (Nat.pos_of_ne_zero hn)
    omega
  have h₁ := control_sum (sharp_control h) (by linarith)
  rw [h₀,add_zero] at h₁
  rw [sharp_rank,h₁,quota] at he
  have hu (j : J) : (X j).rank ≤ m := by
    have hc : missing L P j ≤ totalLoss L P :=
      Finset.single_le_sum (f:=missing L P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hh := data_rank h hz (by linarith) j
    omega
  have ha : Fintype.card J * m ≤ totalRank X := by
    rw [add_mul,mul_assoc,show Fintype.card J * (11*m) = 11*(Fintype.card J*m)
      by rw [mul_left_comm]] at he
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left he) (by decide : 0 < 11)
  intro j
  by_contra hj
  have hl' : totalRank X < ∑ _ : J, m :=
    Finset.sum_lt_sum (fun i _ => hu i) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hu j) hj⟩
  exact not_lt_of_ge ha (by simpa using hl')

end BoundaryDomains.Compiler
