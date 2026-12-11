module

public import Paper.CCAUniform
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace NuSeal

/-- A finite probability law, with its total mass checked in Lean. -/
structure FiniteLaw (I : Type) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace FiniteLaw
open BatchCCA
variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def avg (p : FiniteLaw I) (f : I → ℝ) := ∑ i, p.mass i * f i
noncomputable def tv (p q : FiniteLaw I) := (∑ i, |p.mass i - q.mass i|)/2

noncomputable def uniform [Nonempty I] : FiniteLaw I where
  mass _ := 1/Fintype.card I
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

noncomputable def push (p : FiniteLaw I) [DecidableEq J] (f : I → J) : FiniteLaw J where
  mass j := ∑ i, if f i = j then p.mass i else 0
  nonneg _ := Finset.sum_nonneg fun i _ => by split <;> simp [p.nonneg]
  total := by rw [Finset.sum_comm]; simpa using p.total

theorem avg_uniform [Nonempty I] (f : I → ℝ) : uniform.avg f = mean f := by
  simp only [avg, uniform, mean, div_eq_mul_inv, one_mul, mul_comm (Fintype.card I : ℝ)⁻¹,
    Finset.sum_mul]

theorem avg_push (p : FiniteLaw I) [DecidableEq J] (f : I → J) (g : J → ℝ) :
    (p.push f).avg g = p.avg (fun i => g (f i)) := by
  simp only [avg, push, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]; simp

theorem avg_mono (p : FiniteLaw I) {f g : I → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem avg_const (p : FiniteLaw I) (c : ℝ) : p.avg (fun _ => c) = c := by
  simp [avg, ← Finset.sum_mul, p.total]

theorem avg_sum (p : FiniteLaw I) (f : J → I → ℝ) :
    (p.avg fun x => ∑ j, f j x) = ∑ j, p.avg (f j) := by
  simp only [avg,Finset.mul_sum]; rw [Finset.sum_comm]

theorem avg_pair_div (p : FiniteLaw I) (f g : I → ℝ) (d : ℝ) :
    (p.avg fun x => (f x + g x)/d) = (p.avg f + p.avg g)/d := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, mul_add, ← Finset.sum_mul, Finset.sum_add_distrib]

theorem avg_range (p : FiniteLaw I) {f : I → ℝ} (bound : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ p.avg f ∧ p.avg f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (bound i).1
  · calc
      _ ≤ ∑ i, p.mass i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (bound i).2 (p.nonneg i)
      _ = 1 := by simpa using p.total

theorem avg_close (p : FiniteLaw I) (f g : I → ℝ) (d : ℝ) (h : ∀ i, |f i - g i| ≤ d) :
    |p.avg f - p.avg g| ≤ d := by
  calc
    _ = |∑ i, p.mass i * (f i - g i)| := by simp [avg, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |p.mass i * (f i - g i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p.mass i*d := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (p.nonneg i)]; exact mul_le_mul_of_nonneg_left (h i) (p.nonneg i)
    _ = d := by rw [← Finset.sum_mul, p.total, one_mul]

theorem test_le_tv (p q : FiniteLaw I) (f : I → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |p.avg f - q.avg f| ≤ tv p q := by
  let d i := p.mass i - q.mass i
  have total : ∑ i, d i = 0 := by simp [d, Finset.sum_sub_distrib, p.total, q.total]
  have centered : p.avg f - q.avg f = ∑ i, d i * (f i-1/2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, zero_mul, sub_zero]
    simp [d, avg, sub_mul, Finset.sum_sub_distrib]
  rw [centered]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |d i| * (1/2) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold tv; ring

/-- An indicator of the positive part of the signed mass attains total variation. -/
theorem tv_le_of_tests (p q : FiniteLaw I) (d : ℝ)
    (h : ∀ f : I → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → |p.avg f-q.avg f| ≤ d) : p.tv q ≤ d := by
  classical
  let f (i : I) : ℝ := if q.mass i ≤ p.mass i then 1 else 0
  have point (i) : |p.mass i-q.mass i| = 2*(p.mass i*f i - q.mass i*f i) - (p.mass i-q.mass i) := by
    dsimp only [f]; split <;> rename_i hi
    · rw [abs_of_nonneg (sub_nonneg.mpr hi)]; ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]; ring
  have hit : p.tv q = p.avg f-q.avg f := by
    simp only [tv,point,Finset.sum_sub_distrib,← Finset.mul_sum,p.total,q.total,avg]; ring
  rw [hit]; apply (le_abs_self _).trans
  exact h f (fun i => by dsimp only [f]; split <;> norm_num)

noncomputable def iid (p : FiniteLaw J) (I : Type) [Fintype I] [DecidableEq I] : FiniteLaw (I → J) where
  mass v := ∏ i, p.mass (v i)
  nonneg v := Finset.prod_nonneg fun i _ => p.nonneg (v i)
  total := by rw [← Fintype.prod_sum]; simp [p.total]

@[ext] theorem ext {p q : FiniteLaw I} (h : ∀ i, p.mass i = q.mass i) : p = q := by
  cases p; cases q; congr 1; exact funext h

theorem iid_uniform [Nonempty J] [DecidableEq I] :
    (uniform : FiniteLaw J).iid I = uniform := by
  ext v; simp [iid, uniform]

theorem iid_push {V : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    (p : FiniteLaw J) (f : J → V) :
    ((p.iid I).push (fun a i => f (a i))) = (p.push f).iid I := by
  classical
  ext v
  change (∑ a : I → J, if (fun i => f (a i)) = v then ∏ i, p.mass (a i) else 0) =
    ∏ i, ∑ u : J, if f u = v i then p.mass u else 0
  rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro a _
  by_cases h : ∀ i, f (a i) = v i
  · simp only [ite_true, h]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    have ne : (fun i => f (a i)) ≠ v := fun hv => hi (congrFun hv i)
    rw [ite_eq_right ne, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

theorem pow_loss (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 1) (k : Nat) :
    1-c^k ≤ k*(1-c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have := pow_le_one₀ lo hi (n := k)
    nlinarith [mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr hi)]

private theorem tv_overlap (p q : FiniteLaw J) :
    p.tv q = 1 - ∑ v, min (p.mass v) (q.mass v) := by
  have point (a b : ℝ) : |a-b| = a+b-2*min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [tv, point, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total, q.total]
  ring

theorem iid_tv [DecidableEq I] (p q : FiniteLaw J) :
    (p.iid I).tv (q.iid I) ≤ Fintype.card I * (p.tv q) := by
  let c := ∑ j, min (p.mass j) (q.mass j)
  have h0 : 0 ≤ c := Finset.sum_nonneg fun i _ => le_min (p.nonneg i) (q.nonneg i)
  have h1 : c ≤ 1 := (Finset.sum_le_sum fun i _ => min_le_left (p.mass i) (q.mass i)).trans_eq p.total
  have ov : c^(Fintype.card I) ≤ ∑ v, min ((p.iid I).mass v) ((q.iid I).mass v) := by
    rw [← Finset.card_univ (α := I), ← Finset.prod_const, Fintype.prod_sum]
    apply Finset.sum_le_sum; intro v _
    exact le_min (Finset.prod_le_prod₀ (fun i _ => le_min (p.nonneg _) (q.nonneg _)) (fun i _ => min_le_left _ _))
      (Finset.prod_le_prod₀ (fun i _ => le_min (p.nonneg _) (q.nonneg _)) (fun i _ => min_le_right _ _))
  rw [tv_overlap, tv_overlap]
  exact (sub_le_sub_left ov 1).trans (pow_loss c h0 h1 _)

end FiniteLaw
end NuSeal
