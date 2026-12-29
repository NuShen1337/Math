import Theoretical.Foundations.EtrInput.ScanAddress

/-! # The bounded real assignments before and after compaction -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem pull_row (p : Rows) (i : Fin p.length) (x : Bits → ℝ) :
    (rename p (p.get i)).holds (fun j => x (slot p j.val)) ↔ (p.get i).holds x := by
  have h₀ := restore_field p i (by decide : 0 < 3)
  have h₁ := restore_field p i (by decide : 1 < 3)
  have h₂ := restore_field p i (by decide : 2 < 3)
  generalize p.get i = r at h₀ h₁ h₂ ⊢
  cases r <;> simp [field] at h₀ h₁ h₂ <;> simp_all [rename,Clause.holds]

theorem push_row (p : Rows) (r : Row) (y : Fin (3*p.length+1) → ℝ) :
    (rename p r).holds y ↔ r.holds (fun x => y (address p x)) := by
  cases r <;> exact Iff.rfl

theorem compaction (p : Rows) :
    satisfies p ↔ yesInversion (compact p) := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨fun j => x (slot p j.val),fun j => hx _,fun i => ?_⟩
    exact (pull_row p i x).mpr (he _ (List.get_mem _ _))
  · rintro ⟨y,hy,he⟩
    refine ⟨fun u => y (address p u),fun _ => hy _,fun r hr => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact (push_row p _ y).mp (he i)

end BoundaryDomains.EtrInput
