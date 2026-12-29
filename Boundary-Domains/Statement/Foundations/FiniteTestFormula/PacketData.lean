import Statement.Foundations.FiniteTestFormula.NumberReader

/-! # The fields read from an inversion clause -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

structure Packet where
  kind : ℕ
  first : ℕ
  second : ℕ
  third : ℕ

def packet {d : ℕ} : Clause (Fin d) → Packet
  | .one i => ⟨0,i,0,0⟩
  | .plus i j k => ⟨1,i,j,k⟩
  | .inv i j => ⟨2,i,j,0⟩

def Packet.span (P : Packet) :=
  2 + (P.first+1) + (if P.kind = 0 then 0 else P.second+1) +
    (if P.kind = 1 then P.third+1 else 0)

def readTag (w : List Bool) (k : ℕ) :=
  if w[k]? = some true then 2 else if w[k+1]? = some true then 1 else 0

def readBody (w : List Bool) (tag k : ℕ) : Packet :=
  let i := unaryAt w k
  let a := k + (i+1)
  let j := unaryAt w a
  let b := a + (j+1)
  ⟨tag,i,if tag = 0 then 0 else j,if tag = 1 then unaryAt w b else 0⟩

def readPacket (w : List Bool) (k : ℕ) := readBody w (readTag w k) (k+2)

def headerWord (p : Inversion) (j : ℕ) :=
  unitCode p.vars ++ unitCode p.count ++ ((List.ofFn p.clause).take j).flatMap clauseCode

def cursor (p : Inversion) (j : ℕ) := (headerWord p j).length

def rowData (p : Inversion) (j : ℕ) : Packet :=
  if h : j < p.count then packet (p.clause ⟨j,h⟩) else ⟨0,0,0,0⟩

end BoundaryDomains.Bounded
