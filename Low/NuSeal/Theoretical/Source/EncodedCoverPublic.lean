import Theoretical.Source.EncodedCoverDescriptors

/-! A public row/column index determines the query template. All finite
reindexing here is fixed before runtime input and is charged as output wiring;
no uniform algorithm for arbitrary Fintype enumeration is claimed. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportCNFBridge RegularConstraintGame ProjectionCover
open HolensteinBridge.TotalSource

abbrev rowCount (V D A t : Nat) := Fintype.card (Row (A^t) ((edgeCount V D)^t))
abbrev colCount (V D A t : Nat) := Fintype.card
  (Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t))

def decodedRow (V D A t : Nat) (r : Fin (rowCount V D A t)) : Row (A^t) ((edgeCount V D)^t) :=
  (rowIndex (A^t) ((edgeCount V D)^t)).symm r

def decodedColumn (V D A t : Nat) (c : Fin (colCount V D A t)) :
    Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t) :=
  (colIndex ((V*D)^t) (A^t) ((A*A)^t)).symm c

/-- Cast only the fixed degree component of a public finite mode. -/
def castMode {A D D' t : Nat} (hD : D=D') (m : Mode A D t) : Mode A D' t :=
  (m.1,(fun i => Fin.cast hD (m.2.1 i)),m.2.2)

def publicTemplate {k : Nat} (V D A t D' : Nat) (hD : D=D') (data : List (BitSource k))
    (r : Fin (rowCount V D A t)) (c : Fin (colCount V D A t)) : List (BitSource k) :=
  let row := decodedRow V D A t r
  let col := decodedColumn V D A t c
  queryTemplate (castMode hD (publicMode row.1 row.2.val col)) data (descriptors row.1 col)

theorem publicTemplate_length {k : Nat} (V D A t D' : Nat) (hV : 0<V) (hDpos : 0<D)
    (hD : D=D') (data : List (BitSource k))
    (r : Fin (rowCount V D A t)) (c : Fin (colCount V D A t)) :
    (publicTemplate V D A t D' hD data r c).length ≤
      2*Fintype.card (Mode A D' t)+4+2*data.length+6*t*(V*D+1) := by
  have h := queryTemplate_length_le
    (castMode hD (publicMode (decodedRow V D A t r).1 (decodedRow V D A t r).2.val
      (decodedColumn V D A t c))) data
    (descriptors (decodedRow V D A t r).1 (decodedColumn V D A t c))
    (V*D) (descriptors_bound hV hDpos _ _)
  have he : 2*(t*3)*(V*D+1)=6*t*(V*D+1) := by ring
  simpa only [publicTemplate,descriptors_length,he] using h

/-- The actual finite output count is bounded by the product of its two sides. -/
theorem output_count {V D A t : Nat} {C n d : Nat}
    (h : rowCount V D A t + colCount V D A t ≤ C*n^d) :
    rowCount V D A t * colCount V D A t ≤ C^2*n^(2*d) := by
  have hr : rowCount V D A t ≤ C*n^d := by omega
  have hc : colCount V D A t ≤ C*n^d := by omega
  have hh := Nat.mul_le_mul hr hc
  calc
    _ ≤ (C*n^d)*(C*n^d) := hh
    _=C^2*n^(2*d) := by rw [Nat.mul_comm 2 d,pow_mul]; ring

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.publicTemplate_length
