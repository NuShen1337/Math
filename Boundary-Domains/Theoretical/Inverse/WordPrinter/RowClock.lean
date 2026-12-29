import Statement.Inverse.CounterCode.StreamData
import Theoretical.Inverse.WordPrinter.MoveTime

/-! # Iterating the measured command from the zero file -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action}

theorem stream_of_run (hp : ∀ s : File, s 2=0 → ∃ t n,
    Exec p s t (3*s 0+1+2*n) ((W (s 1)).flatMap letters) ∧
      t 0=n ∧ t 1=s 1+1 ∧ t 2=0 ∧ delay D (s 1) (s 0) ≤ n) :
    ∃ S, Stream p D W S := by
  let A := {s : File // s 2=0}
  have step (s : A) : ∃ t : A,
      Exec p s.val t.val (3*s.val 0+1+2*t.val 0) ((W (s.val 1)).flatMap letters) ∧
      t.val 1=s.val 1+1 ∧ delay D (s.val 1) (s.val 0) ≤ t.val 0 := by
    obtain ⟨u,n,hu,h₀,h₁,h₂,ht⟩ := hp _ s.property
    subst n
    exact ⟨⟨u,h₂⟩,hu,h₁,ht⟩
  choose f hf using step
  let V : ℕ → A := Nat.rec ⟨fun _ => 0,rfl⟩ (fun _ s => f s)
  let S : ℕ → File := fun i => (V i).val
  have hi (i : ℕ) : S i 1=i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hf (V i)).2.1.trans (congrArg Nat.succ ih)
  refine ⟨S,rfl,fun i => ?_,fun i => ?_⟩
  · have he := (hf (V i)).1
    rw [show (V i).val 1=i from hi i] at he
    exact he
  have he := (hf (V i)).2.2
  rw [show (V i).val 1=i from hi i] at he
  exact he

theorem stream (hd : Computable D) (hw : Computable W) :
    ∃ p S, Stream p D W S := by
  obtain ⟨p,hp⟩ := turn_program hd hw
  exact ⟨p,stream_of_run hp⟩

end BoundaryDomains.Counter
