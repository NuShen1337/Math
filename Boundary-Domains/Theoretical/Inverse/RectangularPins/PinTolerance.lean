import Statement.Inverse.RectangularPins.PinData

/-! # Recovering the normalized error with distinct comparison and cut scales -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem pin_distance {s ε : ℝ} {z a b c e : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hl : s-ε < (l:ℝ)/k) (hu : (u:ℝ)/k < s+ε)
    (ha : l*d ≤ k*z + k*a + c) (hb : k*z ≤ u*d + k*b + e) :
    |(z:ℝ)/d - s| < ε + ((a:ℝ)+b)/d + ((c:ℝ)+e)/(k*d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hx : (l:ℝ)/k ≤ (z:ℝ)/d + (a:ℝ)/d + (c:ℝ)/(k*d) := by
    have h : (l:ℝ)*d ≤ (k:ℝ)*z + (k:ℝ)*a + c := by exact_mod_cast ha
    field_simp
    linarith
  have hy : (z:ℝ)/d ≤ (u:ℝ)/k + (b:ℝ)/d + (e:ℝ)/(k*d) := by
    have h : (k:ℝ)*z ≤ (u:ℝ)*d + (k:ℝ)*b + e := by exact_mod_cast hb
    field_simp
    linarith
  rw [add_div,add_div,abs_lt]
  constructor
  · linarith [show (0:ℝ) ≤ (b:ℝ)/d by positivity,show (0:ℝ) ≤ (e:ℝ)/(k*d) by positivity]
  · linarith [show (0:ℝ) ≤ (a:ℝ)/d by positivity,show (0:ℝ) ≤ (c:ℝ)/(k*d) by positivity]

theorem pin_cost_bound {a b c e : ℕ} (hd : 0 < d) (hk : 0 < k) :
    ((a:ℝ)+b)/d + ((c:ℝ)+e)/(k*d) ≤ (((a+b+c+e:ℕ):ℝ))/d := by
  have h : (d:ℝ) ≤ (k:ℝ)*d := by exact_mod_cast Nat.le_mul_of_pos_left d hk
  push_cast
  rw [show (a:ℝ)+b+c+e = ((a:ℝ)+b)+(c+e) by ring,add_div ((a:ℝ)+b)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) h)

end BoundaryDomains.RankRing
