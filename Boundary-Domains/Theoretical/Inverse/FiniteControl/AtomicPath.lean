import Theoretical.Inverse.FiniteControl.ConnectBlocks
import Theoretical.Inverse.CounterCode.Folder

/-! # Single steps and tests in the finite control -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {b : Block}

theorem through_single (s : File) (i : ℕ) (m : Motion) (x : Action) :
    Through (single i m x) s (modifyAt s i m) 1 (letters x) := by
  refine ⟨[x],?_,rfl,by simp⟩
  exact .cons (i:=⟨i,m,plain x,fun _ => none⟩) rfl (.nil _ _)

theorem keep_file (s : File) (i : ℕ) : modifyAt s i .keep=s := by
  exact back _ _

theorem branch (b : Block) (s : File) (i : ℕ) :
    Walk (repeatBlock i b).net (some none) s
      (if bit (s i) then none else some (some b.entry)) s 1 [] := by
  let h : Instruction (Option (Option b.PC)) :=
    ⟨i,.keep,plain .pause,fun bit => if bit then none else some (some b.entry)⟩
  refine ⟨[.pause],?_,rfl,rfl⟩
  have hh : h.act s=s := keep_file _ _
  refine Journey.cons (i:=h) rfl ?_
  rw [hh]
  exact .nil _ _

end BoundaryDomains.Counter
