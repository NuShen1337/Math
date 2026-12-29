import Statement.Foundations.Chains.Systems

/-! # Suppressing constant stretches and retaining the two endpoint bits -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} {g : Word ι → Bool}

theorem compress (g : Word ι → Bool) (a : Bool) (l : List (Word ι)) (z : Word ι) :
    ∃ L, L.Sublist (l ++ [z]) ∧ Alternates g (g z) a L ∧
      changes g a (l ++ [z]) = L.length := by
  induction l generalizing a with
  | nil =>
    by_cases h : g z = a
    · exact ⟨[],by simp, h.symm,by simp [changes,h]⟩
    · exact ⟨[z],by simp,⟨h,rfl⟩,by simp [changes,h]⟩
  | cons x l ih =>
    obtain ⟨L,hL,ha,he⟩ := ih (g x)
    by_cases h : g x = a
    · subst a
      exact ⟨L,hL.cons x,ha,by simp [changes,he]⟩
    · refine ⟨x :: L,hL.cons_cons x,⟨h,ha⟩,?_⟩
      simp [changes,h,he,Nat.add_comm]

theorem two_changes {x y : Word ι} {a e : Bool} {l : List (Word ι)}
    (ha : Alternates g e a (x :: y :: l)) :
    g x ≠ a ∧ g y = a ∧ Alternates g e a l := by
  change g x ≠ a ∧ g y ≠ g x ∧ Alternates g e (g y) l at ha
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have he : g y = a := by
    revert h₁ h₂
    cases g x <;> cases g y <;> cases a <;> decide
  exact ⟨h₁,he,he ▸ h₃⟩

theorem append_top {R : Signs ι} {l : List (Word ι)} (h : l.Pairwise (Compatible R)) :
    (l ++ [fun _ => true]).Pairwise (Compatible R) := by
  rw [List.pairwise_append]
  refine ⟨h,by simp,?_⟩
  intro x _ y hy
  obtain rfl := List.mem_singleton.mp hy
  exact fun _ _ _ => rfl

end BoundaryDomains.Flips
