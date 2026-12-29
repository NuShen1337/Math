import Statement.Inverse.Programs.DivisionData
import Theoretical.Inverse.Programs.ProgramEval

/-! # What the divided list counts on an arbitrary tuple -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}

theorem eval_rename (A : Table W d) (a : V → W) (f : Expr V) :
    eval A (rename a f) = eval (A ∘ a) f := by
  induction f <;> simp_all [rename,eval]

theorem eval_difference (X : Table V d) (f g : Expr V) :
    eval X (difference f g) = eval X f - eval X g := by
  simp [difference,eval,sub_eq_add_neg]

theorem eval_power (X : Table V d) (f : Expr V) (n : ℕ) :
    eval X (power f n) = eval X f ^ n := by
  induction n with
  | zero => simp [power,eval]
  | succ n ih => rw [power,eval,ih,pow_succ]

theorem eval_marker (A : Table (V ⊕ Bool) d) :
    eval A marker = 1 - A (.inr true) := by
  simp [marker,eval_difference,eval]

theorem eval_orbit (A : Table (V ⊕ Bool) d) (m : ℕ) :
    eval A (orbit m) = ∑ j ∈ Finset.range m,
      A (.inr false)^j * (1-A (.inr true)) * (A (.inr false)^j)ᴴ := by
  induction m with
  | zero => simp [orbit,eval]
  | succ n ih =>
    rw [orbit,eval,ih,eval,eval,eval,eval_power,eval_marker,Finset.sum_range_succ]
    rfl

theorem eval_cover (A : Table (V ⊕ Bool) d) (m : ℕ) :
    eval A (coverTest m) = (2:ℂ) • (1 : Square d) - ∑ j ∈ Finset.range m,
      A (.inr false)^j * (1-A (.inr true)) * (A (.inr false)^j)ᴴ := by
  rw [coverTest,eval_difference,eval_orbit,eval]
  norm_num

theorem eval_crossing (A : Table (V ⊕ Bool) d) (i : V) :
    eval A (crossing i) =
      A (.inl i) * A (.inr false) - A (.inr false) * A (.inl i) := by
  rw [crossing,eval_difference]
  rfl

theorem Feasible.restrict (h : Feasible F A) : Feasible F (A ∘ Sum.inl) := by
  exact fun i => h (.inl i)

theorem weight_nonneg (f : Expr V) : 0 ≤ weight f := by
  induction f <;> rw [weight] <;> positivity

theorem length_nonneg (f : Expr V) : 0 ≤ lengthWeight f := by
  induction f with
  | var => exact zero_le_one
  | const => exact le_rfl
  | add _ _ hf hg => exact add_nonneg hf hg
  | mul f g hf hg =>
    exact add_nonneg (mul_nonneg (weight_nonneg f) hg) (mul_nonneg hf (weight_nonneg g))
  | adj _ hf => exact hf

theorem scale_nonneg (m : ℕ) (f : Expr V) : 0 ≤ coverScale m f := by
  have := weight_nonneg f
  have := length_nonneg f
  unfold coverScale
  positivity

variable [Fintype J]

theorem common_one (m : ℕ) (L : J → Expr V) : 1 ≤ commonScale L m := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => scale_nonneg _ _)

theorem scale_le (m : ℕ) (L : J → Expr V) (j : J) :
    coverScale m (L j) ≤ commonScale L m := by
  exact (Finset.single_le_sum (f := fun i => coverScale m (L i))
    (fun _ _ => scale_nonneg _ _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

variable [Fintype V] [DecidableEq V]

theorem divided_cost (A : Table (V ⊕ Bool) d) (L : J → Expr V) (m : ℕ) (t : ℝ) :
    numerator (divide L m) t A =
      ∑ j, (badCount (eval (A ∘ Sum.inl) (L j) * (1-A (.inr true))) t +
        badCount (eval A (coverTest m)) t +
        m.choose 2 * ∑ i, occurrence i (L j) * badCount (eval A (crossing i)) t) := by
  rw [numerator,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [divide,eval,eval_rename,eval_marker,Fintype.sum_sigma,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Finset.mul_sum,
    Nat.mul_assoc,Finset.sum_add_distrib]
  omega

end BoundaryDomains.Program
