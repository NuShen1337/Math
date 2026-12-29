import Paper.Foundations.Groups.RootWord
import Statement.Foundations.GroupProgram.KeyData

/-! # Both coefficients of the table error before minimizing the rank cost -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable [NeZero d] {T U V : Table d} {Z : Sq d}

theorem sharp_charge (h : Links T U V) (hz : Z ∈ unitary (Sq d)) :
    d ≤ (quartic Z).rank + 2*(Z-phase T U V).rank +
      2*(242 * wordConstant 720 * errorSum T U V / Fintype.card K) := by
  have hg : 2 ≤ Fintype.card K := by
    rw [table_count]
    unfold Order characteristic
    decide
  let D := evaluate (readRoots T U V)
  have hw : 1 ≤ (mainWord Order).length := by rw [main_length];decide
  have hh := central_pair (p := Order)
  have h₁ := hh.uniform_expansion characteristic_prime root_count characteristic_bound
    h.1 h.2.1 h.2.2 (letter Order) forty_generators mark_count.le hg
    (D := fun i => (D i).val) (main_alphabet T U V) (mainWord Order) hw
  have h₂ := hh.uniform_expansion characteristic_prime root_count characteristic_bound
    h.1 h.2.1 h.2.2 (letter Order) forty_generators mark_count.le hg
    (D := fun i => ((D i)⁻¹).val) (main_alphabet T U V).inverse (mainWord Order).reverse
    (by simpa only [List.length_reverse] using hw)
  rw [List.length_reverse] at h₂
  rw [main_length] at h₁ h₂
  exact rank_charge hz (word_inverse D (mainWord Order)) h₁ h₂

omit [NeZero d] in
theorem drop_floor {R J N b s : ℕ} (hn : 0 < N)
    (h : d ≤ b + 2*s + 2*(242 * J * R / N)) :
    (d:ℝ) ≤ b + 2*(s:ℝ) + 484*(J:ℝ)/N*R := by
  have ht : (d:ℝ) ≤ b + 2*(s:ℝ) + 2*((242 * J * R / N : ℕ):ℝ) := by exact_mod_cast h
  refine ht.trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  have hh : ((242*J*R/N : ℕ):ℝ)*N ≤ 242*(J:ℝ)*R := by
    exact_mod_cast Nat.div_mul_le_self (242*J*R) N
  linarith

theorem two_charges (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1)
    (hV : V 1 = 1) (hz : Z ∈ unitary (Sq d)) :
    d ≤ (quartic Z).rank + 2*(Z-phase T U V).rank + 2*wordConstant 720*errorSum T U V ∧
    (d:ℝ) ≤ (quartic Z).rank + 2*((Z-phase T U V).rank:ℝ) +
      484*(wordConstant 720:ℝ)/Fintype.card K*errorSum T U V := by
  refine ⟨?_,drop_floor Fintype.card_pos (sharp_charge h hz)⟩
  refine (unit_loss h hT hU hV hz).trans_eq ?_
  unfold unitLoss
  exact Nat.add_comm _ _ |>.trans (congrArg (fun l => (quartic Z).rank + l)
    (Nat.add_comm _ _)) |>.trans (Nat.add_assoc _ _ _).symm

omit [NeZero d] in
theorem coarse_numeric (J R s b : ℕ) (hd : 0 < d) (h : d ≤ b+2*s+2*J*R) :
    0 < 1/(3+2*(J:ℝ)) ∧ 1/(3+2*(J:ℝ)) ≤ ((R+s+b:ℕ):ℝ)/d := by
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  suffices d ≤ (R+s+b) * (3+2*J) by exact_mod_cast this
  nlinarith only [h,Nat.zero_le (J*s),Nat.zero_le (J*b),Nat.zero_le R,Nat.zero_le s,Nat.zero_le b]

theorem coarse_floor (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1)
    (hV : V 1 = 1) (hz : Z ∈ unitary (Sq d)) :
    0 < 1/(3+2*(wordConstant 720:ℝ)) ∧
    1/(3+2*(wordConstant 720:ℝ)) ≤ (firstLoss T U V Z:ℝ)/d := by
  exact coarse_numeric _ _ _ _ (Nat.pos_of_ne_zero (NeZero.ne d)) (two_charges h hT hU hV hz).1

end BoundaryDomains.RootTable
