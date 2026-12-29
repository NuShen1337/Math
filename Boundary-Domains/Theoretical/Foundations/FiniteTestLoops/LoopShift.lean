import Theoretical.Foundations.FiniteTestLoops.LoopAtoms
import Statement.Foundations.FiniteTestLoops.LoopRename

/-! # Extending an input without changing its previous registers -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Tape.push_tail (s : Tape) (i j : ℕ) : (s.push i).atSlot (j+1) = s.atSlot j := by
  simp [Tape.push,Tape.atSlot]

theorem Code.rename_eval (c : Code) {s t : Tape} {r : ℕ → ℕ}
    (hw : s.word = t.word) (he : ∀ i, s.atSlot i = t.atSlot (r i)) :
    (c.rename r).eval t = c.eval s := by
  induction c generalizing s t r with
  | literal n => rfl
  | length => exact congrArg List.length hw.symm
  | slot j => exact (he j).symm
  | read i hi => rw [rename,eval,eval,hi hw he,Tape.atBit,Tape.atBit,hw]
  | gate o a b ha hb => rw [rename,eval,eval,ha hw he,hb hw he]
  | total n p hn hp =>
    rw [rename,eval,eval,hn hw he]
    refine Finset.sum_congr rfl fun i _ => hp hw ?_
    intro j
    cases j with
    | zero => rfl
    | succ j => rw [under,Tape.push_tail,Tape.push_tail,he]
  | carry n m z p hn hm hz hp =>
    rw [rename,eval,eval,hn hw he,hm hw he,hz hw he]
    congr 1
    funext i j
    refine hp hw ?_
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      rw [under,Tape.push_tail,Tape.push_tail]
      cases k with
      | zero => rfl
      | succ k => rw [under,Tape.push_tail,Tape.push_tail,he]

theorem Quick.up (hx : Quick S x) : Quick (extend S) (fun a => x a.1) := by
  obtain ⟨c,hc⟩ := hx
  refine ⟨c.rename Nat.succ,fun a => ?_⟩
  exact (c.rename_eval (s := S a.1) (t := extend S a) (r := Nat.succ) rfl (fun i => (Tape.push_tail _ _ i).symm)).trans (hc a.1)

theorem Pull.up : Pull S (extend S) Prod.fst :=
  ⟨fun _ => rfl,fun i => (Quick.slot i).up⟩

theorem Pull.lift (hf : Pull S T f) : Pull (extend S) (extend T) (fun b => (f b.1,b.2)) := by
  refine ⟨fun b => hf.1 b.1,fun i => ?_⟩
  cases i with
  | zero => exact Quick.index
  | succ i => exact (hf.2 i).up.ext (fun b => (Tape.push_tail _ _ i).symm)

end BoundaryDomains.Bounded
