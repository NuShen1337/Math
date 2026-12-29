import Statement.Bounds.Geometry.Definitions

/-! # A nonzero target with a vanishing radial multiplier -/

noncomputable section
namespace BoundaryDomains.Bounds

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix

theorem zero_multiplier (K : Type) [RCLike K] :
    let r := fun _ : Bool => 1
    let S := fun _ : Bool => (univ : Finset Bool)
    let T : Finset (Bool × Bool) := {(false,true),(true,false)}
    Covers S T ∧ (∀ v, load r S v = 2) ∧
    ∃ (X : Frames K 1 r) (Y : Frames K 3 r) (θ : Coefficients Bool),
      Ortho X ∧ Ortho Y ∧ (∀ u v, θ (u,v) = θ (v,u)) ∧
        ∀ e ∈ T, radialFloor 3 (load r S e.1) (load r S e.2) ≤ θ e ∧ θ e ≤ 1 ∧
          cross Y e = θ e • cross X e ∧ θ e = 0 ∧
            cross X e = 1 ∧ cross Y e = 0 ∧ cross X e ≠ cross Y e := by
  let X : Frames K 1 (fun _ : Bool => 1) := fun _ => 1
  let Y : Frames K 3 (fun _ : Bool => 1) := fun v i _ =>
    if i = (if v then 1 else 0) then 1 else 0
  have hy : Ortho Y := by
    intro v
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    cases v <;> simp [Y]
  have hn (u v : Bool) (h : (u,v) ∈ ({(false,true),(true,false)} : Finset (Bool × Bool))) :
      cross Y (u,v) = 0 := by
    ext i j
    unfold cross
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    cases u <;> cases v <;> simp [Y] at h ⊢
  refine ⟨by simp [Covers],by simp [load],X,Y,0,fun _ => by simp [X],hy,fun _ _ => rfl,?_⟩
  rintro ⟨u,v⟩ h
  have hx : cross X (u,v) = 1 := by simp [X,cross]
  rw [hn u v h,hx]
  norm_num [load,radialFloor]

end BoundaryDomains.Bounds
