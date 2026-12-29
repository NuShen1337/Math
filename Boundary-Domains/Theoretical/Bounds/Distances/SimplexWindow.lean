import Theoretical.Bounds.Distances.SimplexPairs

/-! # Global separation and aspect ratio, even for repeated input vectors -/

noncomputable section
namespace BoundaryDomains.Bounds.Simplex

open Matrix Finset
open scoped Classical

variable {p d m n : ℕ} {γ Φ ε : ℝ} {V : Type} [Fintype V]

theorem label_identity (i j : Labels p) (hs : side i = side j) (hv : vertex i = vertex j) :
    i = j := by
  cases i <;> cases j <;> simp_all [side,vertex]

theorem simplex_size (hg : 0 < γ) (h : p = 1 + ⌈1/γ⌉₊) :
    1 < p ∧ 1/((p:ℝ)-1) ≤ γ := by
  have he := Nat.le_ceil (1/γ)
  have hn : 0 < ⌈1/γ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hp : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have h₁ : 1/γ ≤ (p:ℝ)-1 := by rw [h,Nat.cast_add,Nat.cast_one]; linarith
  rw [div_le_iff₀ hg] at h₁
  exact ⟨hp,(div_le_iff₀ (by linarith : (0:ℝ) < p-1)).mpr (by linarith)⟩

theorem product_window (hg : 0 ≤ γ) (s t : Bool) {q : ℝ} (hq : |q| ≤ 1) :
    |displacement γ s * displacement γ t * q| ≤ γ/4 := by
  have h (s : Bool) : |displacement γ s| = Real.sqrt γ/2 := by
    cases s <;> simp [displacement] <;> positivity
  rw [abs_mul,abs_mul,h,h,← sq,div_pow,Real.sq_sqrt hg,show (2:ℝ)^2=4 by norm_num]
  exact mul_le_of_le_one_right (by positivity) hq

theorem distance_window (hp : 1 < p) (hg : 0 < γ) (hsize : 1/((p:ℝ)-1) ≤ γ)
    (e : Space d p V ≃ Fin n) (u : V → Block ℝ d 1) (hu : ∀ a, pair (u a) (u a) = 1)
    (a b : V) (i j : Labels p) (hne : (a,i) ≠ (b,j)) :
    1 ≤ energy (encode e γ u a i - encode e γ u b j) ∧
      energy (encode e γ u a i - encode e γ u b j) ≤ 1+γ := by
  rw [energy_diff,radius hp hg.le e u hu,radius hp hg.le e u hu,simplex_gram hp]
  by_cases h : (a,side i)=(b,side j)
  · obtain ⟨ha,hs⟩ := Prod.mk.inj h
    have hv : vertex i ≠ vertex j :=
      fun he => hne (Prod.ext ha (label_identity i j hs he))
    have hpos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
    rw [ite_eq_left h,ite_eq_right hv,ha,hs,hu,← sq,displacement_sq hg.le,
      show (1:ℝ)/(2*((p:ℝ)-1)) = (1/2)*(1/((p:ℝ)-1)) by field_simp]
    constructor <;> linarith [show 0 < 1/((p:ℝ)-1) by positivity]
  · rw [ite_eq_right h]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (product_window hg.le (side i) (side j) (unit_pair (hu a) (hu b)))
    constructor <;> linarith

end BoundaryDomains.Bounds.Simplex
