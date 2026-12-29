import Statement.Inverse.Shared.SharedData
import Mathlib.Algebra.Ring.Fin

/-! # Two matchings on a cycle with eight scalar coordinates per pair -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open scoped Fin.CommRing

abbrev PairSite := Fin 4 ⊕ Fin 4
abbrev Sites (n : ℕ) := PairSite × Fin n
abbrev SiteMatrix (n : ℕ) := Matrix (Sites n) (Sites n) ℚ

def sitesEquiv (n : ℕ) : Sites n ≃ Fin (8*n) :=
  Fintype.equivFinOfCardEq (by simp [Sites,PairSite])

def stagger (n : ℕ) [NeZero n] : Equiv.Perm (Sites n) where
  toFun p := (p.1,Sum.elim (fun _ => p.2) (fun _ => p.2 + 1) p.1)
  invFun p := (p.1,Sum.elim (fun _ => p.2) (fun _ => p.2 - 1) p.1)
  left_inv := by rintro ⟨i|i,j⟩ <;> simp
  right_inv := by rintro ⟨i|i,j⟩ <;> simp

def sitesMap (n : ℕ) : SiteMatrix n →ₐ[ℚ] Square (8*n) :=
  ((Algebra.ofId ℚ ℂ).mapMatrix).comp (reindexAlgEquiv ℚ ℚ (sitesEquiv n))

def remainder (u : ℚ) (j : ℕ) := Int.fract ((j:ℚ)*u)

def balance (r : Fin n → ℚ) (p : Sites n) : ℚ :=
  Sum.elim (fun _ => 1+r p.2) (fun _ => 1-r p.2) p.1

def carry (u : ℚ) (p : Sites n) : ℚ :=
  let j := Sum.elim (fun _ => 2*p.2.val) (fun _ => 2*p.2.val+1) p.1
  u - (remainder u (j+1) - remainder u j)

end BoundaryDomains.Program
