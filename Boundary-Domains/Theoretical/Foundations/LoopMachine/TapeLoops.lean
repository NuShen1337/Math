import Theoretical.Foundations.LoopMachine.TapeInput
import Theoretical.Foundations.LoopMachine.UnaryTables

/-! # Stack implementations of sums and bounded feedback -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {s : A → Tape} {n m z : A → ℕ}

theorem Available.total (hs : Available B s) (hn : NumberProgram B n) (c : Code)
    (body : ∀ {D : Type} {P : Frame D} {t : D → Tape}, Available P t →
      NumberProgram P (fun x => c.eval (t x))) :
    NumberProgram B (fun x => ∑ i ∈ Finset.range (n x), c.eval ((s x).push i)) := by
  obtain ⟨l,hl,hb⟩ := hs.bound hn c
  apply hn.total (fun x i => c.eval ((s x).push i)) hl hb
  intro D P π j _ hπ hj
  exact body ((hs.view hπ).push hj)

theorem Available.carry (hs : Available B s)
    (hn : NumberProgram B n) (hm : NumberProgram B m) (hz : NumberProgram B z) (c : Code)
    (body : ∀ {D : Type} {P : Frame D} {t : D → Tape}, Available P t →
      NumberProgram P (fun x => c.eval (t x))) :
    NumberProgram B (fun x => iterate (m x) (z x)
      (fun i j => c.eval (((s x).push i).push j)) (n x)) := by
  let v := fun x => iterate (m x) (z x) (fun i j => c.eval (((s x).push i).push j))
  apply hn.counted v (hm.min hz) hm.small (fun _ _ _ => iterate_le _ _ _ _)
  intro D P π j _ hπ hj hw
  exact (hπ.number hm).min (body (((hs.view hπ).push hj).push hw))

end BoundaryDomains.Bounded.Stack
