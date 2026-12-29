import Statement.Foundations.StackLower.StackModel

/-! # Configurations at the boundaries of command executions -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

abbrev Layout.State (L : Layout) :=
  TM2.Cfg (fun _ : L.Id => Bool) L.Label (Option Bool)

def Layout.cells (L : Layout) (s : Store) : L.Id → Bits := fun i => s i.val

def Layout.atSite (L : Layout) (w : List Command) (s : Store) : L.State :=
  ⟨some (L.label w),none,L.cells s⟩

def Layout.stopped (L : Layout) (s : Store) : L.State := ⟨none,none,L.cells s⟩

def Layout.after (L : Layout) (k : ℕ) (c : L.State) : Option L.State :=
  (flip bind (TM2.step L.code))^[k] (some c)

end BoundaryDomains.Bounded.Stack
