import Paper.Foundations.VariableTrace.AlongState

/-! # A fixed sequence realizes the whole list in every free quotient -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Program
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {V J : Type*} {F : Coeff}

theorem trace_polynomial (w : Ultrafilter ℕ) (A : V → Family m) (g : Expr V) :
    Tendsto (fun i => (eval (fun v => (A v).val i) g).trace / m i) (w : Filter ℕ)
      (𝓝 (tau m w (polynomial (fun v => quotient w (A v)) g))) := by
  rw [polynomial_image]
  have h := tau_limit w (polynomial A g)
  simp_rw [polynomial_at] at h
  exact h

theorem original_model (f : J → Expr V) (X : ∀ i, Table V (m i))
    (hx : ∀ i, Feasible F (X i))
    (hs : ∀ j, Tendsto (fun i => hsSquare (eval (X i) (f j))) atTop (𝓝 0)) :
    ∃ A : V → Family m, (∀ v i, (A v).val i = X i v) ∧
      ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        (∀ v, quotient w (A v) ∈ unitary (Product m w)) ∧
        (∀ j, polynomial (fun v => quotient w (A v)) (f j) = 0) ∧
        ∀ g : Expr V, Tendsto (fun i => (eval (X i) g).trace / m i) (w : Filter ℕ)
          (𝓝 (tau m w (polynomial (fun v => quotient w (A v)) g))) := by
  let A (v : V) : Family m := ⟨fun i => X i v,1,fun i =>
    frame_contraction (Unitary.mem_iff.mp (hx i v).1).1⟩
  refine ⟨A,fun _ _ => rfl,fun w hw => ⟨?_,?_,trace_polynomial w A⟩⟩
  · exact fun v => unitary_image w (fun i => (hx i v).1)
  · exact fun j => (polynomial_zero A (f j)).mpr ((hs j).mono_left hw)

end BoundaryDomains.Along
