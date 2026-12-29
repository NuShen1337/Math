import Theoretical.Foundations.LoopMachine.LoopStep

/-! # A single compiled body for every iteration on every input -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {n l : A → ℕ} {v : A → ℕ → Bits}

theorem compile_step (hn : Small B.mass n) (hl : Small B.mass l)
    (hlim : ∀ x i, i ≤ n x → (v x i).length ≤ l x)
    (step : ∀ {D : Type} (P : Frame D) (π : D → A) (j : D → ℕ),
      (∀ y, j y < n (π y)) → Access B P π → NumberProgram P j →
      WordProgram P (fun y => v (π y) (j y)) →
      WordProgram P (fun y => v (π y) (j y + 1))) :
    Can (fun y : Σ x, Fin (n x) => B.mass y.1)
      (fun y => loopState B n v y.1 y.2.val)
      (fun y => loopState B n v y.1 (y.2.val+1)) := by
  let D := Σ x, Fin (n x)
  let π := fun y : D => y.1
  let j := fun y : D => y.2.val
  let w := fun y : D => v (π y) (j y)
  let r := fun y : D => n (π y) - j y
  let P := active (B.view π) w r j
  have hs : Small (B.view π).mass (fun y => (w y).length) :=
    (hl.view π).mono fun y => hlim _ _ y.2.isLt.le
  have hj : Small (B.view π).mass j := (hn.view π).mono fun y => y.2.isLt.le
  have h := step P π j (fun y => y.2.isLt) (active_access B π w r j)
    (active_index hj) (active_word hs)
  apply (step_body (B := B.view π) (r := r) (j := j) hs h).finish
  intro y
  have he : r y - 1 = n y.1 - (y.2.val+1) := by
    dsimp [r,π,j]
    omega
  simp only [active,Frame.extend,Frame.assign,Frame.view,loopState,he]
  rfl

end BoundaryDomains.Bounded.Stack
