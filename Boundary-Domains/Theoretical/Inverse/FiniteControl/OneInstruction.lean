import Statement.Inverse.CounterCode.MachineData

/-! # Simulation on the finite register file -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {Q : Type} [Fintype Q] (f : Q → Instruction Q) (z x : Q)

theorem single_step (s : File) :
    (machine f z).step (snapshot f x s) = snapshot f ((f x).dest s) ((f x).act s) := by
  apply Prod.ext
  · rfl
  funext i
  change (if i=port f x then (f x).motion.perform (s i.val) else s i.val) =
    write s (f x).addr ((f x).motion.perform (s (f x).addr)) i.val
  by_cases he : i=port f x
  · subst i
    simp [port,write]
  have hn : i.val≠(f x).addr := fun he' => he (Fin.ext he')
  simp [he,write,hn]

theorem next_state (hs : (machine f z).state a=snapshot f x s) :
    (machine f z).state (a+1)=snapshot f ((f x).dest s) ((f x).act s) := by
  rw [Machine.state,hs,single_step]

theorem here_label (hs : (machine f z).state a=snapshot f x s) :
    output (machine f z) (ink f) a=(f x).label := by
  unfold output Machine.line
  rw [hs]
  rfl

end BoundaryDomains.Counter
