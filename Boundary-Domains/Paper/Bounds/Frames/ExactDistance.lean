import Theoretical.Bounds.ExactTests.SupportReduction
import Theoretical.Bounds.Weights.Ports

/-! # Preserving an arbitrary set of distances without fixing the diagonal -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {V : Type} {r : V → ℕ} {T : Finset (V × V)}

theorem distance_gram (Z : Block ℝ d n) (X : V → Block ℝ d 1) (e : V → Fin n)
    (h : ∀ i v, Z i (e v) = X v i 0) (v w : V) :
    energy (X v-X w) =
      (Zᴴ*Z) (e v) (e v) + (Zᴴ*Z) (e w) (e w) - 2*(Zᴴ*Z) (e v) (e w) := by
  have hp (v w : V) : pair (X v) (X w) = (Zᴴ*Z) (e v) (e w) := by
    simp [pair,Matrix.trace,Matrix.mul_apply,h]
  rw [energy_diff,energy,energy,hp,hp,hp]

theorem distances [Fintype V] (T : Finset (V × V)) (X : V → Block ℝ d 1) :
    ∃ (m : ℕ) (Y : V → Block ℝ m 1),
      (∀ a ∈ T, energy (Y a.1 - Y a.2) = energy (X a.1 - X a.2)) ∧
      m * (m+1) ≤ 2*T.card ∧ (m:ℝ) ≤ Real.sqrt (2*T.card) := by
  classical
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let Z : Block ℝ d n := Matrix.of fun i j => X (e.symm j) i 0
  have hz (i v) : Z i (e v) = X v i 0 := by simp [Z]
  let L : Block ℝ n n →ₗ[ℝ] (T → ℝ) := {
    toFun A := fun a => A (e a.val.1) (e a.val.1) + A (e a.val.2) (e a.val.2) -
      2 * A (e a.val.1) (e a.val.2)
    map_add' := by intros; funext; simp; ring
    map_smul' := by intros; funext; simp; ring }
  obtain ⟨m,U,he,_,hm⟩ := compress_real L Z
  let Y := fun v => (Matrix.of fun i _ => U i (e v) : Block ℝ m 1)
  rw [finrank_pi,Fintype.card_coe] at hm
  refine ⟨m,Y,?_,hm,?_⟩
  · intro a ha
    rw [distance_gram U Y e (fun _ _ => rfl),distance_gram Z X e hz]
    exact congrFun he ⟨a,ha⟩
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by nlinarith : m^2 ≤ 2*T.card)

end BoundaryDomains.Bounds.Reduction
