import Statement.Foundations.Groups.RootData
import Statement.Inverse.Shortening.GateData

/-! # Literal identification of the shared root variables -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

abbrev K := LocalTable Order

def key (i : Fin 3) (g : K) : Fin 3 × K :=
  let x := Multiplicative.ofAdd g.y
  if g = right Order x then (i-1,left Order x) else (i,g)

/-- The identity is a constant. The right root in one table uses
the label of the left root in the preceding table. -/
abbrev Label := {l : Fin 3 × K // ∃ i g, g ≠ (1 : K) ∧ key i g = l}

/-- The four power variables are Z, Z₂, Z₃ and Z₄. Each word test has n
private intermediate variables for its n+2 letters. -/
abbrev Register (b n : ℕ) := Label ⊕ Fin 4 ⊕ (Fin b × Fin n)

def item (b n : ℕ) (i : Fin 3) (g : K) : Atom (Register b n) :=
  if h : g = 1 then .one else .var (.inl ⟨key i g,i,g,h,rfl⟩)

def power (b n : ℕ) (r : Fin 4) : Atom (Register b n) := .var (.inr (.inl r))

def conjugate {V : Type} : Atom V → Atom V
  | .one => .one
  | .var i => .rev i
  | .rev i => .var i
  | .neg u => .neg (conjugate u)

def nameRoot (b n : ℕ) (s : Symbol Order) : Atom (Register b n) :=
  let i : Fin 3 := if s.1.1 = 0 then 1 else if s.1.1 = 1 then 0 else 2
  let x := item b n i (left Order s.1.2)
  if s.2 then conjugate x else x

def tableAt (T U V : Table d) (i : Fin 3) : Table d :=
  if i = 0 then T else if i = 1 then U else V

def entry (X : BoundaryDomains.Table (Register b n) d) (i : Fin 3) (g : K) :=
  (item b n i g).read X

end BoundaryDomains.RootTable
