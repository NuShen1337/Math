import Theoretical.Bounds.PortCounting.PowerWeights
import Paper.Bounds.PortCounting.MatchingNumber

/-! # Literal expansion can exceed every polynomial in the input length -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Polynomial FiniteTest

theorem constant_ports (n : ℕ) :
    let w := multiplicities (constantWeight n)
    (∀ i, (copies w i).card = 2^n) ∧ (labels w).card = 2^(n+1) := by
  obtain ⟨_,hd,hw⟩ := constant_data n
  have hi (i : Fin 2) : (copies (multiplicities (constantWeight n)) i).card = 2^n := by
    have h := copy_row hd hw i
    simp only [constantWeight,map_apply,of_apply,Nat.cast_pow,Nat.cast_ofNat,two_mul,
      add_sub_cancel_right] at h
    exact_mod_cast h
  refine ⟨hi,?_⟩
  rw [label_count]
  simp only [hi,max_eq_right (Nat.one_le_two_pow (n := n)),Fin.sum_univ_two]
  rw [pow_succ,mul_two]

theorem port_growth (p : ℕ[X]) :
    ∀ᶠ n : ℕ in atTop, let A := constantWeight n
      (A.map (Nat.cast : ℕ → ℝ)).PosSemidef ∧ (weightWord A).length = 8*n+12 ∧
        (labels (multiplicities A)).card = 2^(n+1) ∧
        p.eval (weightWord A).length < (labels (multiplicities A)).card := by
  filter_upwards [polynomial_small (p.comp (C 8 * X + C 12))] with n h
  simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X] at h
  refine ⟨(constant_data n).1,constant_word n,(constant_ports n).2,?_⟩
  rw [constant_word,(constant_ports n).2,pow_succ]
  omega

end BoundaryDomains.Bounds.Weighted
