import Statement.Bounds.LocalIndex.SmithData
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Index

/-! # The input lattice as a preimage, with its additive index -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

variable [Fact p.Prime]

def readQ (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] (x : Fin d → ℤ_[p]) : Fin d → ℚ_[p] :=
  (T.map (Rat.castHom ℚ_[p])) *ᵥ (fun i => (x i : ℚ_[p]))

def inputs (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] : AddSubgroup (Fin d → ℤ_[p]) where
  carrier := {x | ∃ y : Fin d → ℤ_[p], ∀ i, readQ T p x i = (y i : ℚ_[p])}
  zero_mem' := ⟨0,by simp [readQ,mulVec,dotProduct]⟩
  add_mem' := by
    rintro x z ⟨y,hy⟩ ⟨w,hw⟩
    refine ⟨y+w,fun i => ?_⟩
    have he : readQ T p (x+z) = readQ T p x + readQ T p z :=
      Matrix.mulVec_add _ (fun i => (x i : ℚ_[p])) (fun i => (z i : ℚ_[p]))
    rw [he,Pi.add_apply,hy,hw]
    rfl
  neg_mem' := by
    rintro x ⟨y,hy⟩
    refine ⟨-y,fun i => ?_⟩
    have he : readQ T p (-x) = -readQ T p x :=
      Matrix.mulVec_neg (fun i => (x i : ℚ_[p])) _
    rw [he,Pi.neg_apply,hy]
    rfl

def length (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] : ℕ :=
  Nat.log p (inputs T p).index

def costAt (T : Block ℚ d d) (p : ℕ) : ℕ :=
  if h : p.Prime then @length d T p ⟨h⟩ else 0

def applyZ (p : ℕ) [Fact p.Prime] (M : Block ℤ r d) : Block ℤ_[p] r d :=
  M.map (Int.castRingHom ℤ_[p])

abbrev Digits (p : ℕ) (f : Fin r → ℕ) := (i : Fin r) → ZMod (p ^ f i)

def residues (p : ℕ) [Fact p.Prime] (D : Factors T.num r) :
    (Fin d → ℤ_[p]) →+ Digits p (pole D p) where
  toFun x i := PadicInt.toZModPow (pole D p i) ((applyZ p D.right *ᵥ x) i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Matrix.mulVec_add]

end BoundaryDomains.Bounds.LocalIndex
