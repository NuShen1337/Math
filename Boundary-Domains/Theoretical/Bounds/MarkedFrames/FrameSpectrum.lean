import Theoretical.Bounds.MarkedFrames.MarkedValues
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Multiplicities of positive singular values of the two projection product -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Polynomial
open scoped Matrix
variable {d k l : ℕ}

theorem frame_singular_values {U : Block ℝ d k} {W : Block ℝ d l}
    (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1) (σ : ℝ) (hσ : 0 < σ) :
    let L := (U * Uᴴ) * (W * Wᴴ)
    let C := Uᴴ * W
    rootMultiplicity (σ^2) (Lᴴ * L).charpoly =
      rootMultiplicity (σ^2) (Cᴴ * C).charpoly := by
  intro L C
  have hL : L = U * C * Wᴴ := by simp only [L,C,Matrix.mul_assoc]
  have ht : Lᴴ * L = W * ((Cᴴ * C) * Wᴴ) := by
    rw [hL,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
  have he := charpoly_mul_comm' W ((Cᴴ * C) * Wᴴ)
  rw [← ht,Matrix.mul_assoc (Cᴴ * C),hw,Matrix.mul_one] at he
  have hp (n : ℕ) : rootMultiplicity (σ^2) (Polynomial.X^n) = 0 :=
    rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot,ne_of_gt hσ])
  have hx := congrArg (rootMultiplicity (σ^2)) he
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    hp,hp] at hx
  exact Nat.add_left_cancel hx

theorem Represents.singular_values {V : Type} {r : V → ℕ} {B m : ℕ} {b : ℝ}
    {A : Chart (Index r) B} {Y : Points (Index r) B m} {P : Projections V d}
    (h : Represents A b Y P) :
    ∃ X : Frames ℝ d r, Ortho X ∧ (∀ v, X v * (X v)ᴴ = P v) ∧
      ∀ v w, mark A b Y v w = (-2*b^2) • cross X (v,w) ∧
      ∀ σ : ℝ, 0 < σ →
        rootMultiplicity (σ^2) ((P v * P w)ᴴ * (P v * P w)).charpoly =
          rootMultiplicity (σ^2) ((cross X (v,w))ᴴ * cross X (v,w)).charpoly := by
  obtain ⟨X,hX,he,hm⟩ := h
  refine ⟨X,hX,he,fun v w => ⟨hm v w,fun σ hσ => ?_⟩⟩
  rw [← he v,← he w]
  exact frame_singular_values (hX v) (hX w) σ hσ

end BoundaryDomains.Bounds.Anchor
