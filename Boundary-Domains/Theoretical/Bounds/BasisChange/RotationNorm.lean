import Theoretical.Bounds.BasisChange.BasisEnergy

/-! # Rotations as real isometries of the coded input and the edge target -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem input_rotation (hr : Rᴴ*R = 1) :
    ∃ e : Herm n ≃ₗᵢ[ℝ] Herm n, ∀ x, unpack n (e x) = R * unpack n x * Rᴴ := by
  let f := code n ∘ₗ sandwich R ∘ₗ unpack n
  have hh (x : Herm n) : (R * unpack n x * Rᴴ)ᴴ = R * unpack n x * Rᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,unpack_hermitian,
      Matrix.mul_assoc]
  have hn (x : Herm n) : ‖f x‖ = ‖x‖ := by
    have h : Rᴴ * (Rᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,hr]
    have he := (norm_code_sq (hh x)).trans (rotated_energy _ hr h)
    rw [← norm_code_sq (unpack_hermitian x),code_unpack] at he
    exact (sq_eq_sq₀ (norm_nonneg (f x)) (norm_nonneg x)).mp he
  let g : Herm n →ₗᵢ[ℝ] Herm n := ⟨f,hn⟩
  exact ⟨g.toLinearIsometryEquiv rfl,fun x => unpack_code (hh x)⟩

theorem target_rotation [Fintype V] (hd : ∀ i, D i * (D i)ᴴ = 1) :
    ∃ e : EdgeSpace r ≃ₗᵢ[ℝ] EdgeSpace r, ∀ x, e x = rotateEdges D x := by
  have hn (x : EdgeSpace r) : ‖rotateEdges D x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [edge_energy,edge_energy]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h : ((D i)ᴴ)ᴴ * (D i)ᴴ = 1 := by rw [conjTranspose_conjTranspose,hd]
    exact rotated_energy (edgeBlock x i j) h (hd j)
  let g : EdgeSpace r →ₗᵢ[ℝ] EdgeSpace r := ⟨rotateEdges D,hn⟩
  exact ⟨g.toLinearIsometryEquiv rfl,fun _ => rfl⟩

end BoundaryDomains.Bounds.Budget
