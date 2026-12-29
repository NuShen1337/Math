import Statement.Foundations.StackLower.StackSchedule

/-! # One TM2 statement per command location -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

abbrev Layout.Line (L : Layout) :=
  TM2.Stmt (fun _ : L.Id => Bool) L.Label (Option Bool)

def Layout.jump (L : Layout) (w : List Command) : L.Line :=
  .load (fun _ => none) (.goto (fun _ => L.label w))

def Layout.line (L : Layout) : List Command → L.Line
  | [] => .halt
  | .pass :: w => L.jump w
  | .push i b :: w => .push (L.reg i) (fun _ => b) (L.jump w)
  | .pop i :: w => .pop (L.reg i) (fun _ _ => none) (L.jump w)
  | .read i j :: w => .peek (L.reg i) (fun _ a => a)
      (.push (L.reg j) (fun a => a.getD false) (L.jump w))
  | .seq p q :: w => L.jump (p :: q :: w)
  | .branch i b p q :: w => .peek (L.reg i) (fun _ a => a)
      (.branch (fun a => decide (a = b)) (L.jump (p :: w)) (L.jump (q :: w)))
  | .loop i p :: w => .peek (L.reg i) (fun _ a => a)
      (.branch Option.isSome (L.jump (p :: .loop i p :: w)) (L.jump w))

def Layout.code (L : Layout) (j : L.Label) : L.Line := L.line j.val

end BoundaryDomains.Bounded.Stack
