import Theoretical.Primitives.EncodedOTSupportMenuSource
import Theoretical.Source.SourcePromisePadding
import Theoretical.Circuits.KESelectorCircuit

/-! # Executed upward source padding, with an exact NAND cost

The base source map is not constructed here. This file constructs the missing
postprocessing graph: every larger divisible source dimension is obtained by
rewiring the matrix bits and three NAND gates that synthesize constants.
No YES witness, membership test, or good-menu coordinate is an input.
-/
namespace NuSeal.SourceMapResources
open NandArithmetic EncodedOTSupportMenu

abbrev Bits (n : Nat) := Fin n → Bool
abbrev MatrixWiring (n r t : Nat) := Fin t → Fin r → Option (Fin n)

def readWire {n : Nat} (x : Bits n) (i : Option (Fin n)) : Bool :=
  i.elim false x

def intWire {n : Nat} (x : Bits n) (i : Option (Fin n)) : Int :=
  if readWire x i then 1 else 0

@[simp] theorem readWire_none {n : Nat} (x : Bits n) : readWire x none = false := rfl
@[simp] theorem readWire_some {n : Nat} (x : Bits n) (i : Fin n) : readWire x (some i) = x i := rfl
@[simp] theorem intWire_none {n : Nat} (x : Bits n) : intWire x none = 0 := rfl

/-- A list of input projections and zero constants costs exactly three NANDs,
independently of the number of output wires. The output list is still present
in the ordinary finite circuit representation. -/
def wireCircuit {n out : Nat} (hn : 0 < n) (w : Fin out → Option (Fin n)) : Circuit n out :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants ⟨0, hn⟩)).mapOutput
    (fun i => (w i).elim ((0 : Fin 2).natAdd n) (fun j => j.castAdd 2))

@[simp] theorem wireCircuit_gates {n out : Nat} (hn : 0 < n)
    (w : Fin out → Option (Fin n)) : (wireCircuit hn w).gates = 3 := by
  simp [wireCircuit]

@[simp] theorem wireCircuit_eval {n out : Nat} (hn : 0 < n)
    (w : Fin out → Option (Fin n)) (x : Bits n) (i : Fin out) :
    (wireCircuit hn w).eval x i = readWire x (w i) := by
  cases hw : w i <;>
    simp [wireCircuit, hw, readWire, Fin.append]

def identityMatrixWiring (N : Nat) : MatrixWiring (matrixWidth N) (N^2) (N^2) :=
  fun j i => some (finProdFinEquiv (j, i))

def repeatedWiring {n r t : Nat} (w : MatrixWiring n r t) (a : Nat) :
    MatrixWiring n (a*r) (a*t) := fun j i =>
  if (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm i).1 then
    w (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2 else none

def zeroWiring {n r t : Nat} (w : MatrixWiring n r t) (z : Nat) :
    MatrixWiring n (r+z) t := fun j => Fin.append (w j) (fun _ => none)

def duplicateWiring {n r t : Nat} (w : MatrixWiring n r t) (z : Nat) (ht : 0<t) :
    MatrixWiring n r (t+z) := Fin.append w (fun _ => w ⟨0,ht⟩)

def castWiring {n r t R T : Nat} (w : MatrixWiring n r t) (hr : r=R) (ht : t=T) :
    MatrixWiring n R T := fun j i => w (Fin.cast ht.symm j) (Fin.cast hr.symm i)

def evalMatrixWiring {n r t : Nat} (w : MatrixWiring n r t) (x : Bits n) :
    Fin t → Fin r → Int := fun j i => intWire x (w j i)

@[simp] theorem identityMatrixWiring_eval {N : Nat} (x : Bits (matrixWidth N)) :
    evalMatrixWiring (identityMatrixWiring N) x =
      SourcePaddingCircuit.matrix (decodeMatrix x) := rfl

@[simp] theorem repeatedWiring_eval {n r t : Nat} (w : MatrixWiring n r t)
    (a : Nat) (x : Bits n) :
    evalMatrixWiring (repeatedWiring w a) x =
      SourcePromise.repeatedMatrix (evalMatrixWiring w x) a := by
  funext j i
  simp only [evalMatrixWiring, repeatedWiring, SourcePromise.repeatedMatrix]
  split <;> simp_all

@[simp] theorem zeroWiring_eval {n r t : Nat} (w : MatrixWiring n r t)
    (z : Nat) (x : Bits n) :
    evalMatrixWiring (zeroWiring w z) x =
      SourcePromise.zeroColumns (evalMatrixWiring w x) z := by
  funext j i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [evalMatrixWiring, zeroWiring, SourcePromise.zeroColumns]

@[simp] theorem duplicateWiring_eval {n r t : Nat} (w : MatrixWiring n r t)
    (z : Nat) (ht : 0<t) (x : Bits n) :
    evalMatrixWiring (duplicateWiring w z ht) x =
      SourcePromise.duplicateRows (evalMatrixWiring w x) z ht := by
  funext j i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [evalMatrixWiring, duplicateWiring, SourcePromise.duplicateRows]

@[simp] theorem castWiring_eval {n r t R T : Nat} (w : MatrixWiring n r t)
    (hr : r=R) (ht : t=T) (x : Bits n) :
    evalMatrixWiring (castWiring w hr ht) x =
      SourcePromise.castMatrix (evalMatrixWiring w x) hr ht := rfl

def upwardWiring (N M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M) :
    MatrixWiring (matrixWidth N) (M^2) (M^2) :=
  let a := M/N
  let z := M^2-a*N^2
  let hd := SourcePromise.upward_block_dimension N M hN hNM hdvd
  let hdim : a*N^2+z=M^2 := Nat.add_sub_of_le hd.2
  castWiring (duplicateWiring (zeroWiring (repeatedWiring (identityMatrixWiring N) a) z)
    z hd.1) hdim hdim

@[simp] theorem upwardWiring_eval (N M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M)
    (x : Bits (matrixWidth N)) :
    evalMatrixWiring (upwardWiring N M hN hNM hdvd) x =
      SourcePromise.upwardMatrix N M hN hNM hdvd (SourcePaddingCircuit.matrix (decodeMatrix x)) := by
  simp only [upwardWiring, SourcePromise.upwardMatrix, castWiring_eval,
    duplicateWiring_eval, zeroWiring_eval, repeatedWiring_eval, identityMatrixWiring_eval]

/-- Actual finite NAND code for copies, zero columns, and repeated existing rows. -/
def upwardCircuit (N M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M) :
    Circuit (matrixWidth N) (matrixWidth M) :=
  wireCircuit (by unfold matrixWidth; positivity)
    (fun ji => upwardWiring N M hN hNM hdvd
      (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2)

@[simp] theorem upwardCircuit_gates (N M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M) :
    (upwardCircuit N M hN hNM hdvd).gates = 3 := by simp [upwardCircuit]

theorem upwardCircuit_eval (N M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M)
    (x : Bits (matrixWidth N)) :
    SourcePaddingCircuit.matrix (decodeMatrix ((upwardCircuit N M hN hNM hdvd).eval x)) =
      SourcePromise.upwardMatrix N M hN hNM hdvd (SourcePaddingCircuit.matrix (decodeMatrix x)) := by
  rw [← upwardWiring_eval]
  funext j i
  change (if (upwardCircuit N M hN hNM hdvd).eval x (finProdFinEquiv (j,i)) then 1 else 0) = _
  simp only [upwardCircuit, wireCircuit_eval, Equiv.symm_apply_apply]
  rfl

/-- The base reduction is evaluated once and its outputs are reused. -/
def liftReduction {k N : Nat} (base : Circuit k (matrixWidth N))
    (M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M) : Circuit k (matrixWidth M) :=
  base.comp (upwardCircuit N M hN hNM hdvd)

@[simp] theorem liftReduction_gates {k N : Nat} (base : Circuit k (matrixWidth N))
    (M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M) :
    (liftReduction base M hN hNM hdvd).gates = base.gates+3 := by
  simp [liftReduction]

theorem liftReduction_matrix {k N : Nat} (base : Circuit k (matrixWidth N))
    (M : Nat) (hN : 0<N) (hNM : N≤M) (hdvd : N∣M) (key : Bits k) :
    mappedMatrix (liftReduction base M hN hNM hdvd) key =
      SourcePromise.upwardMatrix N M hN hNM hdvd (mappedMatrix base key) := by
  simp only [mappedMatrix, liftReduction, Circuit.eval_comp]
  exact upwardCircuit_eval N M hN hNM hdvd _

theorem liftReduction_complete {r k cap N : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit k (matrixWidth N)) (M : Nat) (hN : 0<N) (hNM : N≤M)
    (hdvd : N∣M) (h16 : 16∣N) (hbase : MapComplete f base) :
    MapComplete f (liftReduction base M hN hNM hdvd) := by
  intro key hkey
  rw [liftReduction_matrix]
  exact SourcePromise.upwardMatrix_yes N M hN hNM hdvd h16 _ (hbase key hkey)

theorem liftReduction_sound {r k cap N : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit k (matrixWidth N)) (M : Nat) (hN : 0<N) (hNM : N≤M)
    (hdvd : N∣M) (hbase : MapSound f base) :
    MapSound f (liftReduction base M hN hNM hdvd) := by
  intro key hkey
  rw [liftReduction_matrix]
  exact SourcePromise.upwardMatrix_no N M hN hNM hdvd _ (hbase key hkey)

end NuSeal.SourceMapResources

#print axioms NuSeal.SourceMapResources.upwardCircuit_eval
#print axioms NuSeal.SourceMapResources.liftReduction_gates
#print axioms NuSeal.SourceMapResources.liftReduction_complete
#print axioms NuSeal.SourceMapResources.liftReduction_sound
