import Paper.Inverse.FieldCounts.StrictPayment
import Paper.Inverse.FieldCounts.FieldCosts

/-! # Strict reverse comparisons, including the surplus on every control clique -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Program Factor

variable [Fintype J] (f : J → Expr V)

theorem sharp_field_read {B : ℕ} (hb : 11*2^53 ≤ B)
    (h : ∀ j, ∀ X : Table V (m*copies F), (L j).value X = eval X (f j))
    (hm : 0 < m) :
    price F f (m*copies F) 0 ≤ (quota L B:ℝ) - optimum F (sharpGraph L B) (11*m) 0 := by
  obtain ⟨P,X,hp,he⟩ := named_optimum F L B (11*m) (le_refl 0)
  obtain ⟨Y,hf,hu⟩ := sharp_field_remainder hp hb
  rw [← he]
  have hs := scaled_price (S := Sum.elim P X ∘ sharpName L B) f h hf hm (copies_pos F) hu
  exact (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))).trans hs

theorem sharp_field_comparison
    (h : ∀ j, ∀ X : Table V (m*copies F), (L j).value X = eval X (f j)) (hm : 0 < m) :
    price F f (m*copies F) 0 ≤
      (quota L (2^240):ℝ) - optimum F (sharpGraph L (2^240)) (11*m) 0 ∧
    (quota L (2^240):ℝ) - optimum F (sharpGraph L (2^240)) (11*(m*copies F)) 0 ≤
      price F f m 0 := by
  exact ⟨sharp_field_read f (by decide) h hm,sharp_field_write L _ f h hm⟩

variable [Fintype V]

theorem global_read_charge {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hp : Fits F (sharpEdge L) 0 (Sum.elim P X))
    (h : ∀ j, ∀ Y : Table V (m*copies F), (L j).value Y = eval Y (f j))
    (hm : 0 < m) :
    price F f (m*copies F) 0 +
      (((primaryWeight J-11*(2^53*Fintype.card J))*globalLoss L P:ℕ):ℝ)/(11*m) ≤
        (globalQuota L:ℝ) - score (Sum.elim P X ∘ globalName L) := by
  obtain ⟨Y,hf,hu⟩ := global_field_remainder hp
  exact scaled_price f h hf hm (copies_pos F) hu

theorem global_field_read
    (h : ∀ j, ∀ X : Table V (m*copies F), (L j).value X = eval X (f j))
    (hm : 0 < m) :
    price F f (m*copies F) 0 ≤ (globalQuota L:ℝ) - optimum F (globalEdge L) (11*m) 0 := by
  obtain ⟨P,X,hp,he⟩ := global_optimum F L (11*m) (le_refl 0)
  rw [← he]
  exact (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))).trans (global_read_charge f hp h hm)

end BoundaryDomains.Compiler
