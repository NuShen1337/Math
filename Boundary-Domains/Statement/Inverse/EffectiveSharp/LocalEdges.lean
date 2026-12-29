import Statement.Inverse.TestGraphs.ReadersData

/-! # Testing only the reader or trial named at an endpoint -/

namespace BoundaryDomains.Compiler.SharpCode

open Reader

variable {R K : Type} [DecidableEq R] [DecidableEq K]

set_option synthInstance.maxSize 2048 in
def readerBit (x y : Reader.Vertex) : Bool :=
  letI : Decidable (Reader.edge x y) := by unfold Reader.edge; infer_instance
  decide (Reader.edge x y)

set_option synthInstance.maxSize 2048 in
def through (D : Layout R K) (r : R) (x y : Site R K) : Bool :=
  decide (∃ i j, x = D.atReader r i ∧ y = D.atReader r j ∧ readerBit i j = true)

def inside (D : Layout R K) : Site R K → Site R K → Bool
  | .inl (k,i),.inl (l,j) => decide (k = l ∧ i ≠ j)
  | .inl (k,i),.inr (r,a) => through D r (rail k i) (arm r a)
  | .inr (r,a),y => through D r (arm r a) y

set_option synthInstance.maxSize 2048 in
def blocked (S : Tests R K) (x : Control R K) : Control R K → Bool
  | .inl (some u,i) =>
    letI : Decidable (S.ban u x) := by unfold Tests.ban; infer_instance
    decide (i = 0 ∧ S.ban u x)
  | _ => false

def controlBit (S : Tests R K) (x y : Control R K) : Bool :=
  inside S.layout x y || blocked S x y

set_option synthInstance.maxSize 2048 in
def dataBit (u v : K) (x : Control R K) : Bool :=
  decide (x = testSite u ∨ ∃ i ≠ 0, x = rail (some v) i)

end BoundaryDomains.Compiler.SharpCode
