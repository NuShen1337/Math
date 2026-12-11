import Theoretical.Machines.Core.ClockedModel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle

namespace GridTiling

abbrev Cell (w : Nat) := Fin (2 ^ w) × Fin (2 ^ w)
abbrev Matching := Bool × Bool

structure Instance (w d : Nat) where
  side : Nat
  fits : side ≤ 2 ^ w
  horizontal : Fin d → Fin d → Bool
  vertical : Fin d → Fin d → Bool
  cornerTile : Fin d

variable {w d : Nat}

def inside (T : Instance w d) (c : Cell w) : Prop :=
  c.1.val < T.side ∧ c.2.val < T.side

def corner (T : Instance w d) (c : Cell w) : Prop :=
  (c.1.val = 0 ∨ c.1.val + 1 = T.side) ∧ (c.2.val = 0 ∨ c.2.val + 1 = T.side)

def index (c : Cell w) : Nat := c.1.val * 2 ^ w + c.2.val

def oriented (vertical : Bool) (c e : Cell w) : Prop :=
  if vertical then c.2 = e.2 ∧ c.1.val + 1 = e.1.val
  else c.1 = e.1 ∧ c.2.val + 1 = e.2.val

def axisCoordinate (vertical : Bool) (c : Cell w) : Nat :=
  if vertical then c.1.val else c.2.val

def matchingEdge (T : Instance w d) (m : Matching) (c e : Cell w) : Prop :=
  inside T c ∧ inside T e ∧ oriented m.1 c e ∧ (axisCoordinate m.1 c % 2 == 1) = m.2

def permitted (T : Instance w d) (vertical : Bool) (a b : Fin d) : Bool :=
  if vertical then T.vertical a b else T.horizontal a b

structure Selection (w d : Nat) where
  cell : Cell w
  tile : Fin d

def legal (T : Instance w d) (r : Selection w d) : Prop :=
  inside T r.cell ∧ (corner T r.cell → r.tile = T.cornerTile)

def related (T : Instance w d) (r s : Selection w d) : Prop :=
  index r.cell < index s.cell ∧
    ∀ v : Bool, oriented v r.cell s.cell → permitted T v r.tile s.tile = true

def PartialCount (T : Instance w d) (k : Nat) : Prop :=
  ∃ v : Fin k → Selection w d, (∀ i, legal T (v i)) ∧
    ∀ i j, i < j → related T (v i) (v j)

def MaxPartialCount (T : Instance w d) (k : Nat) : Prop :=
  PartialCount T k ∧ ∀ l, PartialCount T l → l ≤ k

abbrev Site (T : Instance w d) := Fin T.side × Fin T.side

def embedSite (T : Instance w d) (p : Site T) : Cell w :=
  (⟨p.1.val, p.1.isLt.trans_le T.fits⟩, ⟨p.2.val, p.2.isLt.trans_le T.fits⟩)

def FullTiling (T : Instance w d) : Prop :=
  ∃ label : Site T → Fin d,
    (∀ p, corner T (embedSite T p) → label p = T.cornerTile) ∧
    ∀ (v : Bool) p q, oriented v (embedSite T p) (embedSite T q) → permitted T v (label p) (label q) = true

abbrev Feature (w : Nat) := Unit ⊕ (Matching × (Unit ⊕ Fin (w + w)))
abbrev Check (d : Nat) := Fin d ⊕ (Matching × (Fin d × Fin d))
abbrev RecordBits (w d : Nat) :=
  ClockedLayout.Trace (w + w + 1) (Fintype.card (Feature w)) (Fintype.card (Check d))

abbrev queryCount (w d : Nat) :=
  w + w + 1 + (Fintype.card (Feature w) + Fintype.card (Check d))

structure Layout (w d : Nat) where
  feature : Feature w ≃ Fin (Fintype.card (Feature w))
  check : Check d ≃ Fin (Fintype.card (Check d))

noncomputable def abstractLayout (w d : Nat) : Layout w d :=
  ⟨Fintype.equivFin (Feature w), Fintype.equivFin (Check d)⟩

def matchingSlots : Matching ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Number each field group in order, with row-major slots within products. -/
def standardLayout (w d : Nat) : Layout w d where
  feature :=
    let key := (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin (w + w)))).trans finSumFinEquiv
    let matchingFields := (Equiv.prodCongr matchingSlots key).trans finProdFinEquiv
    ((Equiv.sumCongr finOneEquiv.symm matchingFields).trans finSumFinEquiv).trans
      (finCongr (by simp [Feature, Matching]))
  check :=
    let labels := finProdFinEquiv (m := d) (n := d)
    let matchingFields := (Equiv.prodCongr matchingSlots labels).trans finProdFinEquiv
    ((Equiv.sumCongr (Equiv.refl (Fin d)) matchingFields).trans finSumFinEquiv).trans
      (finCongr (by simp [Check, Matching]))

noncomputable abbrev featureSlot (i : Feature w) := Fintype.equivFin (Feature w) i
noncomputable abbrev checkSlot (i : Check d) := Fintype.equivFin (Check d) i

def featureGuard (i : Check d) (j : Feature w) : Prop :=
  match i, j with
  | _, .inl _ => True
  | .inl _, .inr _ => False
  | .inr (m, _), .inr (m', _) => m = m'

def clockGuard (i : Check d) (j : Fin (w + w + 1)) : Prop :=
  match i with
  | .inl _ => j.val < w + w
  | .inr _ => False

def graphIn (layout : Layout w d) : SignedDAG (queryCount w d) :=
  ClockedLayout.graphWithClockGuards
    (fun i j => featureGuard (layout.check.symm i) (layout.feature.symm j))
    (fun i j => clockGuard (layout.check.symm i) j)

noncomputable def graph (w d : Nat) : SignedDAG (queryCount w d) :=
  graphIn (abstractLayout w d)

/-- The two endpoints of the one edge incident at this cell in the given matching. -/
noncomputable def incident (T : Instance w d) (m : Matching) (c : Cell w) : Option (Cell w × Cell w) := by
  classical
  exact if h : ∃ e : Cell w × Cell w, matchingEdge T m e.1 e.2 ∧ (c = e.1 ∨ c = e.2)
    then some (Classical.choose h) else none

noncomputable def matchingKey (T : Instance w d) (m : Matching) (c : Cell w) : Bool × Cell w :=
  match incident T m c with
  | none => (false, c)
  | some e => (true, e.1)

def addressBits (c : Cell w) : Transcript (w + w) := binaryTranscript (w + w) (index c)

def clockBits (c : Cell w) (phase : Bool) : Transcript (w + w + 1) := Fin.snoc (addressBits c) phase

noncomputable def featureBits (T : Instance w d) (c : Cell w) (i : Feature w) : Bool :=
  match i with
  | .inl _ => true
  | .inr (m, .inl _) => (matchingKey T m c).1
  | .inr (m, .inr bit) => addressBits (matchingKey T m c).2 bit

noncomputable def checkBits (T : Instance w d) (s : Selection w d) (i : Check d) : Bool :=
  match i with
  | .inl a => s.tile == a
  | .inr (m, a, b) =>
    if permitted T m.1 a b then false else
      match incident T m s.cell with
      | none => false
      | some e => if s.cell = e.1 then (s.tile == a) else !(s.tile == b)

noncomputable def realRecordIn (layout : Layout w d) (T : Instance w d) (s : Selection w d) :
    RecordBits w d :=
  ClockedLayout.assemble (clockBits s.cell false)
    (fun i => featureBits T s.cell (layout.feature.symm i))
    (fun i => checkBits T s (layout.check.symm i))

noncomputable def realRecord (T : Instance w d) (s : Selection w d) : RecordBits w d :=
  realRecordIn (abstractLayout w d) T s

def separator (d : Nat) (c : Cell w) : RecordBits w d :=
  ClockedLayout.assemble (clockBits c true) (fun _ => false) (fun _ => false)

def AcceptingIn (layout : Layout w d) (T : Instance w d) (v : RecordBits w d) : Prop :=
  ∃ s, legal T s ∧ v = realRecordIn layout T s

def Accepting (T : Instance w d) (v : RecordBits w d) : Prop :=
  AcceptingIn (abstractLayout w d) T v

noncomputable def outputIn (layout : Layout w d) (T : Instance w d) (v : RecordBits w d) : Bool :=
  @decide (AcceptingIn layout T v) (Classical.propDecidable _)

noncomputable def output (T : Instance w d) (v : RecordBits w d) : Bool :=
  outputIn (abstractLayout w d) T v

end GridTiling

end NPOracle
