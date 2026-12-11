module

public import Paper.ScalarVariation
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace NuSeal.FiniteLaw
open BatchCCA

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

theorem avg_swap (p : FiniteLaw X) (q : FiniteLaw Y) (f : X → Y → ℝ) :
    (p.avg fun x => q.avg (f x)) = q.avg (fun y => p.avg fun x => f x y) := by
  unfold avg; simp only [Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _; ring

theorem avg_plus (p : FiniteLaw X) (f g : X → ℝ) :
    (p.avg fun x => f x+g x) = p.avg f+p.avg g := by simp [avg,mul_add,Finset.sum_add_distrib]

theorem avg_scalar (p : FiniteLaw X) (f : X → ℝ) (c : ℝ) :
    (p.avg fun x => c*f x) = c*p.avg f := by
  simp only [avg,Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring

theorem avg_single [DecidableEq X] (p : FiniteLaw X) (x : X) :
    (p.avg fun y => if y=x then (1:ℝ) else 0) = p.mass x := by simp [avg,mul_ite]

private theorem mean_sq [Nonempty X] (f : X → ℝ) : (mean f)^2 ≤ mean (fun x => (f x)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : X => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  unfold mean; rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have c : (0:ℝ) ≤ Fintype.card X := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right h c]

private theorem tv_sq [Nonempty Y] (p : FiniteLaw Y) :
    (p.tv uniform)^2 ≤ (Fintype.card Y:ℝ)/4 * ((∑ y, p.mass y^2) - 1/(Fintype.card Y:ℝ)) := by
  let n : ℝ := Fintype.card Y
  have np : 0<n := by dsimp [n]; positivity
  have moments : (∑ y, (p.mass y-1/n)^2) = (∑ y, p.mass y^2)-1/n := by
    simp_rw [sub_sq]; simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      two_mul,Finset.sum_add_distrib,p.total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change _ - _ + n*_ = _; field_simp; ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : Y => (1:ℝ)) (fun y => |p.mass y-1/n|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,moments] at h
  change ((∑ y, |p.mass y-1/n|)/2)^2 ≤ n/4 * _
  nlinarith only [h]

/-- The leftover-hash estimate for a uniform seed and an arbitrary finite source. -/
theorem universal_hash_sq [Nonempty A] [Nonempty Y] [DecidableEq Y]
    (p : FiniteLaw X) (h : A → X → Y)
    (universal : ∀ x z, x ≠ z → (mean fun a => if h a x = h a z then (1:ℝ) else 0) ≤
                                  1/(Fintype.card Y:ℝ)) :
    (mean fun a => (p.push (h a)).tv uniform)^2 ≤ (Fintype.card Y:ℝ)/4 * ∑ x,p.mass x^2 := by
  classical
  let n : ℝ := Fintype.card Y
  let L (a : A) := p.push (h a)
  let g (a : A) (x z : X) : ℝ := if h a x=h a z then 1 else 0
  have moment (a) : (∑ y, (L a).mass y ^ 2) = p.avg fun x => p.avg fun z => g a x z := by
    calc
      _ = (L a).avg (L a).mass := by simp only [avg,pow_two]
      _ = p.avg (fun x => (L a).mass (h a x)) := avg_push p _ _
      _ = _ := by apply congrArg (avg p); funext x; simp [L,push,avg,g,eq_comm,mul_ite]
  have one (x z : X) : (mean fun a => g a x z) ≤ (if x=z then 1 else 0) + 1/n := by
    by_cases eqn : x=z
    · subst z; simp [g]; positivity
    · rw [ite_eq_right eqn,zero_add]; exact universal x z eqn
  have second : (mean fun a => ∑ y,(L a).mass y^2) ≤ (∑ x,p.mass x^2) + 1/n := by
    simp_rw [moment,← avg_uniform,avg_swap (uniform : FiniteLaw A) p,avg_uniform]
    apply (avg_mono p (fun x => avg_mono p (one x))).trans_eq
    simp only [avg_plus,avg_const]; simp [avg,pow_two,mul_ite]
  apply (mean_sq _).trans
  apply (mean_mono fun a => tv_sq (L a)).trans
  change (mean fun a => n/4*((∑ y,(L a).mass y^2)-1/n)) ≤ _
  rw [← avg_uniform,avg_scalar]
  simp only [avg_uniform,mean_sub,mean_const]
  exact mul_le_mul_of_nonneg_left (by linarith only [second]) (div_nonneg (Nat.cast_nonneg _) (by norm_num))

end NuSeal.FiniteLaw
