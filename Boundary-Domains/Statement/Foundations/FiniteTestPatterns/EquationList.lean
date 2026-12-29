import Statement.Foundations.FiniteTestPatterns.BoundedWord

/-! # Equation lists before adding the rows used by the graph printer -/

noncomputable section
namespace BoundaryDomains.Bounded

open Program

/-- Equation types and their variable positions. A list may have no equations,
and a declared variable need not occur in any of them. -/
structure EquationList (I W : Type) where
  count : ℕ
  vars : ℕ
  kind : Fin count → I
  wire : Fin count → W → Fin vars

variable {I W : Type} (p : EquationList I W)

def EquationList.apply (L : I → Expr W) (j : Fin p.count) : Expr (Fin p.vars) :=
  Program.rename (p.wire j) (L (p.kind j))

/-- Wire zero is new. Each final row requests the zero polynomial and
mentions one wire, including zero. The original rows use the successor wires. -/
def EquationList.pad : BoundedList I (Option W) where
  count := p.count + (p.vars+1)
  vars := p.vars+1
  positive := by omega
  kind := Fin.append (fun j => some (p.kind j)) (fun _ => none)
  wire := Fin.append (fun j w => Option.elim w 0 (fun a => (p.wire j a).succ))
    (fun v _ => v)
  covers v := ⟨Fin.natAdd p.count v,none,by rw [Fin.append_right]⟩

def EquationList.tape [Fintype I] [Fintype W] := p.pad.tape

end BoundaryDomains.Bounded
