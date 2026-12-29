import Theoretical.Foundations.FiniteTestLoops.WordBasis

/-! # Concatenating words and fixed literals -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem append_bit (u v : List Bool) (i : ℕ) :
    (u ++ v)[i]? = some true ↔
      u[i]? = some true ∨ u.length ≤ i ∧ v[i-u.length]? = some true := by
  by_cases h : i < u.length
  · rw [List.getElem?_append_left h]
    simp [not_le_of_gt h]
  · rw [List.getElem?_append_right (le_of_not_gt h),List.getElem?_eq_none (le_of_not_gt h)]
    simp [le_of_not_gt h]

theorem Emit.append {u v : A → List Bool} (hu : Emit S u) (hv : Emit S v) :
    Emit S (fun a => u a ++ v a) := by
  refine ⟨(hu.1.add hv.1).ext (fun _ => List.length_append.symm),?_⟩
  apply (hu.2.or ((hu.1.up.le Quick.index).and (hv.up.atIndex (Quick.index.sub hu.1.up)))).ext
  intro a
  exact (append_bit _ _ _).symm

theorem Emit.literal (l : List Bool) : Emit S (fun _ => l) := by
  induction l with
  | nil => exact (Emit.replicate (.const 0) false).ext (fun _ => rfl)
  | cons b l ih =>
    exact ((Emit.replicate (.const 1) b).append ih).ext (fun _ => rfl)

end BoundaryDomains.Bounded
