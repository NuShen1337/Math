import Statement.Foundations.RetainedCode.KeptIndex

/-! # The graph on surviving answers and the two-vertex fallback -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

def Games.keptGraph (H : Games) (e : ℕ) : Graph where
  n := H.before e (H.width e)
  G := {
    Adj i j := H.edge e (H.restore e i) (H.restore e j)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }

def Games.keptLabel (H : Games) (z : ℕ × ℕ) : ℕ :=
  H.q z.1 (H.restore z.1 z.2)

def Games.listed (H : Games) : Samples where
  table e := if H.survive e then H.keptGraph e else Graph.clique 2
  m e := if H.survive e then H.questions e else 2

def Games.listedLabel (H : Games) (z : ℕ × ℕ) : ℕ :=
  if H.survive z.1 then H.keptLabel z else z.2

end BoundaryDomains.Effective
