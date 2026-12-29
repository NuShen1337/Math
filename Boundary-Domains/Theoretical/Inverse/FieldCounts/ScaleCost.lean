import Theoretical.Inverse.Recovery.TotalPrice

/-! # Dividing by the physical order only once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Program

theorem scaled_payment (B a c x n r m q k b : ℕ) (hb : 11*r ≤ B)
    (hx : x*k+n ≤ q*(m*k) + r*(c*k)) (he : a+c = b*(11*m)) :
    (B*a + 11*x)*k + 11*n + ((B - 11*r)*c)*k ≤ (B*b + q)*(11*m)*k := by
  have h := paid_columns B (a*k) (c*k) (x*k) n r (m*k) q hb hx
  rw [← Nat.add_mul,he] at h
  calc
    _ = B*(a*k) + 11*(x*k) + 11*n + (B-11*r)*(c*k) := by ring
    _ ≤ _ := h
    _ = _ := by ring

theorem scaled_price {I : Type} [Fintype I] [Fintype J] {L : J → Row V}
    (f : J → Expr V) {Y : Table V (m*k)} {S : Table I (11*m)} {q r : ℕ}
    (h : ∀ j, ∀ X : Table V (m*k), (L j).value X = eval X (f j))
    (hy : Feasible F Y) (hm : 0 < m) (hk : 0 < k)
    (he : totalRank S*k + 11*shortCount L Y 0 + r*k ≤ q*(11*m)*k) :
    price F f (m*k) 0 + (r:ℝ)/(11*m) ≤ (q:ℝ) - score S := by
  have hr : numerator f 0 Y = shortCount L Y 0 := by
    simp only [shortCount,h,numerator]
  have hv : (totalRank S:ℝ)*k + 11*(shortCount L Y 0:ℝ) + r*k ≤ (q:ℝ)*(11*m)*k := by
    exact_mod_cast he
  apply le_trans (add_le_add_left (price_le f 0 hy) _)
  rw [hr,score,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end BoundaryDomains.Compiler
