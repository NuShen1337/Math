import Theoretical.Inverse.Switches.InvariantBlock
import Theoretical.Inverse.Switches.SwitchRank

/-! # Recovering the entire switched-off rank from the auxiliary program -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable {W K : Type} [Fintype W] [DecidableEq W] [Fintype K]
  {G : K → Expr W} {X : Table (Switched V W) d}

theorem cut_charge (G : K → Expr W) (X : Table (Switched V W) d) :
    numerator (cutList G) 0 X =
      ∑ j, ((eval (auxiliary X) (G j) * defect (X (.inr none))).rank +
        ∑ i, occurrence i (G j) * (defect (X (.inr none)) * auxiliary X i -
          auxiliary X i * defect (X (.inr none))).rank) := by
  rw [numerator,Fintype.sum_sum_type]
  simp only [cutList,eval_switched,eval_cross,badCount_at_zero,
    Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib]

theorem cut_lower (hG : ∀ m, 0 < m → ∀ U : Table W m,
    Feasible .complex U → m ≤ numerator G 0 U) (hx : Feasible F X) :
    Module.finrank ℂ (1-defect (X (.inr none))).mulVecLin.ker ≤ numerator (cutList G) 0 X := by
  let Y := defect (X (.inr none))
  obtain ⟨m,Z,hz,hy,hm,hs⟩ := kernel_frame Y
  rw [← hm]
  rcases (Nat.eq_zero_or_pos m) with h₀ | h₀
  · exact h₀.le.trans (Nat.zero_le _)
  choose U hu hc using fun i => restrict_unitary hz hy hs (auxiliary X i) (hx.aux i).1
  have hU : Feasible .complex U := fun i => ⟨hu i,fun _ _ => trivial⟩
  refine (hG m h₀ U hU).trans ?_
  rw [cut_charge,numerator]
  apply sum_le_sum
  intro j _
  rw [badCount_at_zero]
  have h := (intertwine_expr (auxiliary X) U Z (fun i => (hx.aux i).1) hu
    (fun i => (Y * auxiliary X i - auxiliary X i * Y).rank) hc (G j)).1
  exact (switch_readout _ Y _ Z hz hy).trans (Nat.add_le_add le_rfl h)

variable [Fintype J]

theorem limited_charge (L : J → Expr V) (G : K → Expr W) (X : Table (Switched V W) d) :
    numerator (limitGate L G) 0 X =
      (∑ j, (eval (X ∘ Sum.inl) (L j) * (1 - defect (X (.inr none)))).rank) +
      Fintype.card J * numerator (cutList G) 0 X := by
  rw [numerator,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [limitGate,Sum.elim_inl,Sum.elim_inr,eval_guarded,numerator,
    badCount_at_zero,sum_const,card_univ,smul_eq_mul]

theorem limited_read (L : J → Expr V) (hG : ∀ m, 0 < m → ∀ U : Table W m,
    Feasible .complex U → m ≤ numerator G 0 U) (hx : Feasible F X) :
    numerator L 0 (X ∘ Sum.inl) ≤ numerator (limitGate L G) 0 X := by
  rw [limited_charge,numerator]
  simp only [badCount_at_zero]
  have h := sum_le_sum (s := univ) fun j _ =>
    (switch_loss (eval (X ∘ Sum.inl) (L j)) (defect (X (.inr none)))).trans
      (Nat.add_le_add le_rfl (cut_lower hG hx))
  simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] using h

end BoundaryDomains.Program
