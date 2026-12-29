import Statement.Inverse.Shortening.GateData

/-! # Spelling out repeated coefficients in a gate -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

def Gate.letters : Gate V → List (List (Atom V))
  | .record z x y => [[z],[.neg x,y]]
  | .mean p q r => [[p.1],[p.2],[p.1],[p.2],[.neg q.1],[.neg q.2],[.neg r.1],[.neg r.2]]
  | .root p => [[p.1],[p.2]]

def charged (S : List (List (Atom V))) := (S.map fun w => max 1 w.length).sum

def rowValue (X : Table V d) (S : List (List (Atom V))) :=
  (S.map fun w => (w.map fun a => a.read X).prod).sum

end BoundaryDomains.Short
