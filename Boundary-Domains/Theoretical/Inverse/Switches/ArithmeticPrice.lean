import Theoretical.Inverse.Switches.CircularRoot
import Theoretical.Inverse.Switches.SwitchInputs
import Theoretical.Inverse.Orders.Cover

/-! # The arithmetic switch recovers all the lost ranks at each rational order -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open RankCost

theorem arithmetic_zero (L : J → Expr V) (d : ℕ) :
    ∃ X : Table (Switched V Unit) d, Feasible .complex X ∧
      ∀ j, eval X (arithmetic L j) = 0 := by
  obtain ⟨T,ht,hq⟩ := complex_quartic_zero d
  have hT : Feasible .complex (fun _ : Unit => T) := fun _ => ⟨ht,fun _ _ => trivial⟩
  let X := switchTuple (fun _ : V => (1 : Square d)) (-1) (fun _ : Unit => T)
  refine ⟨X,(feasible_identity _ _).switched_on hT,?_⟩
  have he : X (.inr none) = -1 := rfl
  have ha : auxiliary X () = T := rfl
  rintro (j|j)
  · rw [arithmetic,Sum.elim_inl,eval_guarded,he,gate_on,sub_self,Matrix.mul_zero]
  · rw [arithmetic,Sum.elim_inr,eval_switched,eval_quartic,eval,ha,hq,Matrix.zero_mul]

variable [Fintype J]

theorem arithmetic_charge (L : J → Expr V) (X : Table (Switched V Unit) d) :
    numerator (arithmetic L) 0 X =
      (∑ j, (eval (X ∘ Sum.inl) (L j) * (1 - defect (X (.inr none)))).rank) +
      Fintype.card J * (quartic (auxiliary X ()) * defect (X (.inr none))).rank := by
  rw [numerator,Fintype.sum_sum_type]
  simp only [arithmetic,Sum.elim_inl,Sum.elim_inr,eval_guarded,eval_switched,
    eval_quartic,eval,badCount_at_zero,sum_const,card_univ,smul_eq_mul]

theorem arithmetic_price (hf : F = .rational ∨ F = .gaussian) (L : J → Expr V)
    (hd : 0 < d) : price F (arithmetic L) d 0 = price F L d 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨X,hx,hp⟩ := price_attained F L d 0
    let T : Table Unit d := fun _ => 1
    refine (price_le _ _ (hx.switched_off (show Feasible F T from feasible_identity _ _))).trans ?_
    rw [arithmetic_charge,← hp]
    have hh : switchTuple X 1 T ∘ Sum.inl = X := rfl
    simp [hh,show switchTuple X 1 T (.inr none) = 1 from rfl,gate_off,numerator,badCount_at_zero]
  · obtain ⟨X,hx,hp⟩ := price_attained F (arithmetic L) d 0
    refine (price_le _ _ hx.main).trans ?_
    rw [← hp,arithmetic_charge]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    have hu := det_of_full (full_quartic hf (hx.aux ()).1 (hx.aux ()).2)
    simp only [numerator,badCount_at_zero,← card_univ]
    exact switch_compensation univ (fun j => eval (X ∘ Sum.inl) (L j)) _ _ hu

end BoundaryDomains.Program
