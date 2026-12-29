import Paper.Inverse.ActualControls.ChargedPanels
import Paper.Inverse.Divisibility.RankEquality

/-! # A cap table supplies actual unitary witnesses at the stated threshold -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}
variable [Fintype J] {L : J → Row V}

theorem full_witness {T : Table (Sharp L (2^240)) (11*m)} (hm : 0 < m)
    (h : Fits F (sharpGraph L (2^240)) z T)
    (hz : 0 ≤ z) (ht : z ≤ 1/2^102) (hi : (quota L (2^240):ℝ) ≤ score T) :
    ∃ (P : Table (Node L) (11*m)) (X : Table J (11*m)) (A : Table V m),
      Fits F (sharpEdge L) z (Sum.elim P X) ∧
      (∀ w, ∃ i, sharpName L (2^240) i = sharpName L (2^240) w ∧
        T i = Sum.elim P X (sharpName L (2^240) w) ∧ (T w).rank ≤ (T i).rank) ∧
      (∀ j b, totalRank (P ∘ (setup L).layout.label (markAt L j b)) = 11*m) ∧
      (∀ j, (X j).rank = m) ∧ Feasible .complex A ∧
      ∀ j, ‖(L j).value A‖ ≤ 2^107*z := by
  obtain ⟨P,X,hp,hw,hs⟩ := select_sharp h hz
  have he := hi.trans hs
  have hh := full_data hp hz ht hm he
  rw [score,le_div_iff₀ (by positivity)] at he
  have hc : quota L (2^240)*(11*m) ≤ totalRank (Sum.elim P X ∘ sharpName L (2^240)) :=
    by exact_mod_cast he
  obtain ⟨U,hu⟩ := sharp_remainder hp hz ht (B:=2^240) (by decide)
  have hf : totalLoss L P = 0 := by
    by_contra hn
    have hg := Nat.mul_pos (show 0 < 2^240-11*2^53 by decide) (Nat.pos_of_ne_zero hn)
    omega
  refine ⟨P,X,tuple U,hp,hw,saturated_marks hp ht hf,hh,tuple_feasible U,fun j => ?_⟩
  have hn : badCount ((L j).value (tuple U)) (2^107*z) ≤ shortCount L (tuple U) (2^107*z) :=
    single_le_sum (f:=fun k => badCount ((L k).value (tuple U)) (2^107*z))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  obtain ⟨B,hb,hr⟩ := spectral_cut ((L j).value (tuple U)) (show 0 ≤ 2^107*z by positivity)
  have h₀ : B.rank = 0 := by omega
  rwa [vanishes h₀,sub_zero] at hb

end BoundaryDomains.Compiler
