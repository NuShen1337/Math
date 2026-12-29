import Statement.Inverse.TraceGate.TraceGateData
import Statement.Inverse.Shortening.MeanData

/-! # Variables and tests of the rational lower-trace list -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

abbrev GateVar (I : Type) (k : ℕ) := I ⊕ (I × Fin k × Fin k × Bool)

abbrev GateTest (I : Type) (k : ℕ) :=
  I × (Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ I)

def signs (T : Table (GateVar I k) d) : Table I d := fun v => T (.inl v)

def units (T : Table (GateVar I k) d) (v : I) (i j : Fin k) : Table Bool d :=
  fun b => T (.inr (v,i,j,b))

def slotMatrix (T : Table (GateVar I k) d) (v : I) : SlotBox k d :=
  Matrix.of fun i j => Short.half (units T v i j false) (units T v i j true)

def selection (T : Table (GateVar I k) d) : Table I d :=
  fun v => meanSign (signs T v)

end BoundaryDomains.RankRing
