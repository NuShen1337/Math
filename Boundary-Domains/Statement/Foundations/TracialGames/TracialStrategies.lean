import Statement.Foundations.Saturation.ArenaStrategy
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite tracial strategies and the synchronous supremum -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

/-- A tracial state on a concrete finite-dimensional unital star algebra.
The trace need not agree with normalized trace in the given representation. -/
structure FiniteTrace (A : StarSubalgebra ℂ (Square d)) where
  value : A →ₗ[ℂ] ℂ
  unit : value 1 = 1
  cyclic : ∀ X Y, value (X * Y) = value (Y * X)
  adjoint : ∀ X, value (star X) = star (value X)
  positive : ∀ X, 0 ≤ (value (star X * X)).re

def rejection (G : Arena m n) (M : Strategy m n d) : Square d :=
  ∑ x, ∑ y, (G.weight x y : ℂ) •
    ∑ a, ∑ b, if G.bad x y a b then M x a * M y b else 0

/-- Synchronous strategies in §2.4 of Mousavi, Nezhadi and Yuen.
The flag adds the commutation requirement in Definition 2.14. -/
def finitePlay (G : Arena m n) (oracle : Bool) (t : ℝ) : Prop :=
  ∃ d, 0 < d ∧ ∃ (A : StarSubalgebra ℂ (Square d)) (τ : FiniteTrace A)
    (M : Strategy m n d), Measurement M ∧ (∀ x a, M x a ∈ A) ∧
    (oracle = true → ∀ x y, (∃ a b, G.bad x y a b = true) →
      ∀ i j, Commute (M x i) (M y j)) ∧
    ∃ h : rejection G M ∈ A, (τ.value ⟨rejection G M,h⟩).re ≤ t

def tracePairing (A : StarSubalgebra ℂ (Square d)) : A →ₗ[ℂ] Module.Dual ℂ A where
  toFun X :=
    { toFun := fun Y => ((X.val : Square d) * Y.val).trace
      map_add' := fun Y Z => by
        change (X.val * (Y.val + Z.val)).trace = _
        rw [Matrix.mul_add, trace_add]
      map_smul' := fun c Y => by
        change (X.val * (c • Y.val)).trace = c • _
        rw [Matrix.mul_smul,trace_smul] }
  map_add' := fun X Y => by
    apply LinearMap.ext
    intro Z
    change ((X.val + Y.val) * Z.val).trace = (X.val*Z.val).trace + (Y.val*Z.val).trace
    rw [Matrix.add_mul,trace_add]
  map_smul' := fun c X => by
    apply LinearMap.ext
    intro Y
    change ((c • X.val)*Y.val).trace = c • (X.val*Y.val).trace
    rw [Matrix.smul_mul,trace_smul]

def acceptance (G : Arena m n) (M : Strategy m n d) : Square d :=
  ∑ x, ∑ y, (G.weight x y : ℂ) •
    ∑ a, ∑ b, if G.bad x y a b then 0 else M x a * M y b

/-- A finite synchronous strategy of value at least s. The flag enforces
Definition 2.14 on every nontrivial question pair. -/
def finiteScore (G : Arena m n) (oracle : Bool) (s : ℝ) : Prop :=
  ∃ d, 0 < d ∧ ∃ (A : StarSubalgebra ℂ (Square d)) (τ : FiniteTrace A)
    (M : Strategy m n d), Measurement M ∧ (∀ x a, M x a ∈ A) ∧
    (oracle = true → ∀ x y, (∃ a b, G.bad x y a b = true) →
      ∀ i j, Commute (M x i) (M y j)) ∧
    ∃ h : acceptance G M ∈ A, s ≤ (τ.value ⟨acceptance G M,h⟩).re

/-- Value one as a supremum over finite-dimensional synchronous strategies. -/
def fullSync (G : Arena m n) : Prop :=
  ∀ t : ℝ, 0 < t → finiteScore G false (1-t)

end BoundaryDomains.Effective
