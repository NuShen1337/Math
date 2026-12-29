import Statement.Bounds.LocalIndex.LatticeData

/-! # Single-prime powers, zero directions and the residue map in a local basis -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open scoped Classical

open Matrix

variable {d p : ℕ} [Fact p.Prime]

def depth : Option ℤ → ℕ
  | none => 0
  | some k => (-k).toNat

def localPower (p : ℕ) [Fact p.Prime] : Option ℤ → ℚ_[p]
  | none => 0
  | some k => (p : ℚ_[p])^k

def changedDigits (V : (Block ℤ_[p] d d)ˣ) (k : Fin d → Option ℤ) :
    (Fin d → ℤ_[p]) →+ Digits p (depth ∘ k) where
  toFun x i := PadicInt.toZModPow (depth (k i)) (((V⁻¹).val *ᵥ x) i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Matrix.mulVec_add]

end BoundaryDomains.Bounds.LocalIndex
