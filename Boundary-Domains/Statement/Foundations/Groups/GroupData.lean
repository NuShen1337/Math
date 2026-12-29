import Statement.Foundations.Experiments.Model
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Index

/-! # Common statement data for the group and rank estimates -/

noncomputable section

namespace BoundaryDomains.Forms

open Finset

variable {ι : Type*} [Fintype ι]

def side (x y : ℝ) : ℝ :=
  (x+y)*(x-1/3)^2/2048 + (1+3*x)/(8*(1-x))*(x+2*y-1)

end BoundaryDomains.Forms

namespace BoundaryDomains.RankCost

open Matrix Module

variable {d : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def quartic (Z : Sq d) := Z^4-Z^3-Z^2-Z+1

end BoundaryDomains.RankCost

namespace BoundaryDomains.RankCost

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

def smallTrace : ℂ := (1-(Real.sqrt 13 : ℂ))/2

def largeTrace : ℂ := (1+(Real.sqrt 13 : ℂ))/2

def quadratic (z : ℂ) (Z : Sq d) : Sq d := Z^2-z • Z+1

def shifted (z : ℂ) (Z : Sq d) : Sq d := Z-z • (1 : Sq d)

end BoundaryDomains.RankCost

namespace BoundaryDomains.RankCost

open Matrix

variable {d : ℕ}

def ExpansionBound (W : Sq d) (c : ℕ) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (a : ℂ), 3/2 ≤ ‖a‖ →
    d ≤ (shifted a (σ.toRingHom.mapMatrix W)).rank + c

end BoundaryDomains.RankCost

namespace BoundaryDomains.LocalRepair

open Module LinearMap
open RankCost

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G]

def rankOf (A : End ℂ V) : ℕ := finrank ℂ (LinearMap.range A)

def residual (T : G → End ℂ V) (g h : G) : End ℂ V := T g * T h - T (g*h)

def kernelFamily {ι : Type*} (A : ι → End ℂ V) : Submodule ℂ V := ⨅ i, LinearMap.ker (A i)

def commonKernel (T : G → End ℂ V) := kernelFamily (fun i : G × G => residual T i.1 i.2)

end BoundaryDomains.LocalRepair

namespace BoundaryDomains.LocalRepair

open Module LinearMap
open RankCost

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G] {S : Type*}

def Generates (s : S → G) : Prop :=
  ∀ g : G, ∃ w : List S, (w.map s).prod = g

def rowKernel (s : S → G) (T : G → End ℂ V) :=
  kernelFamily (fun i : S × G => residual T (s i.1) i.2)

end BoundaryDomains.LocalRepair

namespace BoundaryDomains.LocalRepair

open RankCost Matrix Finset

variable {d : ℕ} {G : Type*} [Group G]

def gap (u v : (Sq d)ˣ) : ℕ := ((u : Sq d) - (v : Sq d)).rank

def shift (T : G → (Sq d)ˣ) (g h : G) : (Sq d)ˣ := T (g*h) * (T h)⁻¹

def charge (T : G → (Sq d)ˣ) (a b : G) : ℕ := gap (T a * T b) (T (a*b))

variable [Fintype G]

def mass (T : G → (Sq d)ˣ) := ∑ g, ∑ h, charge T g h

end BoundaryDomains.LocalRepair

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped ComplexConjugate
open RankCost

variable {d : ℕ}

abbrev Frame (d : ℕ) := unitary (Sq d)

def resolve (U : Frame d) (a : Fin d → ℝ) : Sq d :=
  (U : Sq d) * diagonal (fun k => (a k : ℂ)) * (U : Sq d)ᴴ

def weight (U V : Frame d) (i j : Fin d) : ℝ :=
  Complex.normSq (((U : Sq d)ᴴ * (V : Sq d)) i j)

def pairWeight (U : Fin 3 → Frame d) (i j : Fin 3 × Fin d) : ℝ :=
  if i.1 = j.1 then 0 else weight (U i.1) (U j.1) i.2 j.2

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix
open RankCost

variable {d : ℕ}

def center (A K J : Sq d) : ℝ :=
  ((1-A*K-A*K)*(1-A*J-A*J)).trace.re

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped ComplexOrder ComplexConjugate
open RankCost

variable {d : ℕ}

def trSquare (X : Sq d) : ℝ := (X*X).trace.re

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped ComplexOrder ComplexConjugate
open RankCost

variable {d : ℕ}

def scaling (a : Fin d → ℝ) : Sq d :=
  diagonal (fun i => (↑(Real.sqrt (1-a i))⁻¹ : ℂ))

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix
open scoped ComplexOrder
open RankCost

variable {d : ℕ}

def energy (A B : Sq d) := trSquare ((B-A)*(A+B)⁻¹)

def cross (A B C : Sq d) := center A (A+B)⁻¹ (A+C)⁻¹

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

def distortion (x : ℝ) : ℝ := ((x-1)/(1+x))^2

def clipped (r x y : ℝ) : ℝ := if r^2*distortion x ≤ 1 then y else 0

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open RankCost

variable {d : ℕ} {ι : Type*}

def wordConstant (n : ℕ) : ℕ := n*(1+2^51*n^2)

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

def logDet (A : Sq d) : ℝ := Real.log ‖A.det‖

def pairLoss (A B : Sq d) : ℝ := logDet (A+B) - (logDet A + logDet B)/2

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

def offset (B : Sq d) : Sq d := 1 - (1+B)⁻¹ - (1+B)⁻¹

def stepForm (H : Sq d) : Sq d := 1 + (1/8 : ℝ) • H

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

def pull (M X : Sq d) := Mᴴ*X*M

def Invariant (ρ : G →* Sq d) (X : Sq d) : Prop := ∀ g, pull (ρ g) X = X

def Admissible (ρ : G →* Sq d) (A : Sq d) : Prop := A.PosDef ∧ Invariant ρ A

def Isometric (ρ : G →* Sq d) : Prop := Invariant ρ 1

variable [Fintype G]

def average (ρ : G →* Sq d) (X : Sq d) : Sq d :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, pull (ρ g) X

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

def transport (ρ : G →* Sq d) {J : Sq d} (hJ : IsUnit J) : G →* Sq d where
  toFun g := J⁻¹*ρ g*J
  map_one' := by
    rw [map_one,Matrix.mul_one,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hJ)]
  map_mul' g k := by
    rw [map_mul,← Matrix.mul_assoc _ (J⁻¹*ρ k) J,← Matrix.mul_assoc _ J⁻¹ (ρ k),
      Matrix.mul_assoc _ J J⁻¹,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hJ)]
    simp only [Matrix.mul_one,Matrix.mul_assoc]

def NearAt (ρ : G →* Sq d) (A B C : Sq d) (ε : ℝ) : Prop :=
  ∀ D : Sq d, Admissible ρ D → pairLoss A B + pairLoss A C ≤ pairLoss D B + pairLoss D C + ε

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {K L : Type} [Group K] [Group L]

def totalLoss (A B C : Sq d) : ℝ := pairLoss A B + pairLoss B C + pairLoss C A

def Stationary (ρ : G →* Sq d) [Fintype G] (A B C : Sq d) (η : ℝ) : Prop :=
  ∀ (J : Sq d) (hJ : IsUnit J), pull J A = 1 →
    trSquare (average (transport ρ hJ) (offset (pull J B)+offset (pull J C))) ≤ 16*η

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

def tprod (X Y : Sq d) : ℝ := (X*Y).trace.re

variable {G : Type} [Group G] [Fintype G]

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

def PerpFixed (ρ : G →* Sq d) (A : Sq d) : Prop :=
  ∀ B : Sq d, Invariant ρ B → tprod B A = 0

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

structure CentralPair (i : X →* G) (j : Y →* G) (c : Y → X →* G) : Prop where
  generate : Subgroup.closure (Set.range i ∪ Set.range j) = ⊤
  central : ∀ y x g, c y x * g = g * c y x
  swap : ∀ y x, j y * i x = i x * j y * c y x
  distrib : ∀ y z x, c (y*z) x = c y x * c z x

variable {ρ : G →* Sq d} {i : X →* G} {j : Y →* G} {c : Y → X →* G}

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

variable {ρ : G →* Sq d} {i : X →* G} {j : Y →* G} {c : Y → X →* G}

variable [Fintype X]

def SplitAt (ρ : G →* Sq d) (c : Y → X →* G) (A : Sq d) (y : Y) : Prop :=
  average (ρ.comp (c y)) A = A ∨ average (ρ.comp (c y)) A = 0

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

def Adjacent (i j : X →* G) (ρ σ : G →* Sq d) (δ : ℝ) : Prop :=
  ∀ x, ((σ (j x) - ρ (i x)).rank : ℝ) ≤ 2*δ

variable [Fintype G] [Fintype X] [NeZero d]

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

open LocalRepair

def occurs (T : G → (Sq d)ˣ) (M : Sq d) : Prop :=
  ∃ g, M = (T g : Sq d) ∨ M = ((T g)⁻¹ : (Sq d)ˣ).val

def repairAt (T : G → (Sq d)ˣ) (φ : ℂ ≃+* ℂ) (ρ : G →* Sq d) (δ : ℝ) : Prop :=
  ∀ g, ((ρ g - φ.toRingHom.mapMatrix (T g : Sq d)).rank : ℝ) ≤ δ

def joinsAt (i j : X →* G) (T U : G → (Sq d)ˣ) : Prop :=
  ∀ x, T (i x) = U (j x)

def mapFamily (T : G → (Sq d)ˣ) (φ : ℂ ≃+* ℂ) (g : G) : (Sq d)ˣ :=
  Units.map (φ.toRingHom.mapMatrix : Sq d →+* Sq d).toMonoidHom (T g)

variable [Fintype G]

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

open LocalRepair

variable {T U V : G → (Sq d)ˣ} {ι : Type*}

def Alphabet (T U V : G → (Sq d)ˣ) (D : ι → Sq d) : Prop :=
  ∀ a, occurs T (D a) ∨ occurs U (D a) ∨ occurs V (D a)

variable [Fintype G] [Fintype X] [NeZero d]

end BoundaryDomains.Forms

namespace BoundaryDomains.Forms

def characteristic : ℕ := 2123366429

def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel+1, b, n => (residue p fuel (b*b%p) (n/2) * (b^(n%2))) % p

end BoundaryDomains.Forms
