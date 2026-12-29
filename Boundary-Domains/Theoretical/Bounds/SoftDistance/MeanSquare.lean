import Theoretical.Bounds.SoftDistance.TranslateMeans

/-! # Bounds for the common recentering correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}
variable [Fintype V] {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem translation_bounds [Nonempty V] (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ) :
    (Fintype.card V:ℝ)-1 ≤ 2*∑ v, energy (translate X v) ∧
    2*(∑ v, energy (translate X v)) ≤
      (Fintype.card V:ℝ)-1+(Fintype.card V:ℝ)*(Φ^2-1) := by
  have hn : (0:ℝ) < Fintype.card V := by positivity
  have hl := sum_le_sum (s:=univ) fun u _ => (distance_total hΦ hx u).1
  have hu := sum_le_sum (s:=univ) fun u _ => (distance_total hΦ hx u).2
  simp only [centered_distance,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at hl hu
  constructor
  · apply (mul_le_mul_iff_right₀ hn).mp
    linarith
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith

theorem augment_energy (a : ℝ) (z : Block ℝ d 1) :
    energy (augment a z) = a^2 + energy z := by
  rw [vector_energy,vector_energy,Fin.sum_univ_succ]
  simp only [augment,of_apply]
  change a^2 + (∑ i, (z i 0)^2) = _
  rfl

theorem lifted_diff (X : V → Block ℝ d 1) (u v : V) :
    energy (lifted X u-lifted X v) = energy (X u-X v) := by
  have h : lifted X u-lifted X v = augment 0 (translate X u-translate X v) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      change Real.sqrt (1/(2*Fintype.card V))-Real.sqrt (1/(2*Fintype.card V)) = 0
      exact sub_self _
    | succ i => rfl
  rw [h,translate_diff,augment_energy]
  ring

theorem lifted_bound [Nonempty V] (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ) (v : V) :
    |energy (lifted X v)-1/2| ≤ Φ^2-1 := by
  obtain ⟨hl,hu⟩ := translation_bounds hΦ hx
  obtain ⟨hv,hv'⟩ := distance_total hΦ hx v
  rw [centered_distance] at hv hv'
  have hn : (0:ℝ) < Fintype.card V := by positivity
  rw [lifted,augment_energy,Real.sq_sqrt (by positivity),abs_le]
  have h := div_mul_cancel₀ 1 (show 2*(Fintype.card V : ℝ) ≠ 0 by positivity)
  have h0 : (0:ℝ) ≤ Fintype.card V * (Φ^2-1) :=
    mul_nonneg hn.le (by nlinarith)
  constructor <;> apply (mul_le_mul_iff_right₀ hn).mp <;> linarith only [h,h0,hl,hu,hv,hv']

theorem lifted_cross [Nonempty V] (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ)
    (u v : V) (h : u ≠ v) : |pair (lifted X u) (lifted X v)| ≤ 3*(Φ^2-1)/2 := by
  have hl := lifted_diff X u v
  rw [energy_diff (lifted X u)] at hl
  obtain ⟨hu,hu'⟩ := abs_le.mp (lifted_bound hΦ hx u)
  obtain ⟨hv,hv'⟩ := abs_le.mp (lifted_bound hΦ hx v)
  obtain ⟨ha,hb⟩ := hx u v h
  rw [abs_le]
  constructor <;> linarith

end BoundaryDomains.Bounds.Local
