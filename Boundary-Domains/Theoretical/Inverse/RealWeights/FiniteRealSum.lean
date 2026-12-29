import Theoretical.Inverse.RealWeights.SelectReal
import Theoretical.Foundations.Oracle.BoundedSum

/-! # Variable length sums of uniformly computable real numbers -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem extra_places (n k : ℕ) :
    (n:ℝ)*(1/2:ℝ)^(k+n) ≤ (1/2:ℝ)^k := by
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  rw [pow_add,mul_left_comm,show (1/2:ℝ)^n = 1/2^n by rw [div_pow,one_pow]]
  exact mul_le_of_le_one_right (by positivity) (by rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]; exact hn)

theorem finite_sum {u : A × ℕ → ℝ} {n : A → ℕ}
    (hu : Measures X u) (hn : Run X n) :
    Measures X (fun a => ∑ i ∈ range (n a), u (a,i)) := by
  obtain ⟨r,hr,he⟩ := hu
  have hg : Run X (fun v : (A × ℕ) × ℕ => r ((v.1.1,v.2),v.1.2 + n v.1.1)) :=
    hr.comp ((Run.fst.left.pair Run.snd).pair (Run.fst.right.nadd (hn.comp Run.fst.left)))
  refine ⟨_,hg.qsum (hn.comp Run.fst),fun a k => ?_⟩
  rw [Rat.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => he (a,i) (k+n a)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact extra_places (n a) k

theorem segment_measure (hw : Measures X W) (hp : Computes X B) :
    Measures X (segment W B) := by
  exact finite_sum ((chosen_measure hw hp).comp Run.snd) Run.id

end BoundaryDomains.Digit
