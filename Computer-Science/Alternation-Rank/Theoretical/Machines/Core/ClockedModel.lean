import Statement

namespace NPOracle

namespace ClockedLayout

variable {c f a : Nat}

abbrev Trace (c f a : Nat) := Transcript (c + (f + a))

def clock (x : Trace c f a) (i : Fin c) : Bool :=
  x (i.castAdd (f + a))

def features (x : Trace c f a) (i : Fin f) : Bool :=
  x ((i.castAdd a).natAdd c)

def replies (x : Trace c f a) (i : Fin a) : Bool :=
  x ((i.natAdd f).natAdd c)

def assemble (u : Transcript c) (v : Transcript f) (w : Transcript a) : Trace c f a :=
  Fin.addCases u (Fin.addCases v w)

def clockSlot (a f : Nat) (i : Fin c) : Fin (c + (f + a)) := i.castAdd (f + a)

def featureSlot (c a : Nat) (i : Fin f) : Fin (c + (f + a)) := (i.castAdd a).natAdd c

def replySlot (c f : Nat) (i : Fin a) : Fin (c + (f + a)) := (i.natAdd f).natAdd c

def graph (guard : Fin a → Fin f → Prop) : SignedDAG (c + (f + a)) where
  pos i j := ∃ x y, i = replySlot c f x ∧ j.val = (featureSlot c a y).val ∧ guard x y
  neg i j := j.val < c ∧ i.val < c + f ∨
    ∃ x y, i = replySlot c f x ∧ j.val = (featureSlot c a y).val ∧ guard x y

def clockGuardEdge (guard : Fin a → Fin c → Prop) (i : Fin (c + (f + a))) (j : Fin i.val) : Prop :=
  ∃ x y, i = replySlot c f x ∧ j.val = (clockSlot a f y).val ∧ guard x y

/-- The three-stage graph with optional dual-sign checks of clock fields.
Clock and feature vertices retain their original edges. -/
def graphWithClockGuards (guard : Fin a → Fin f → Prop) (extra : Fin a → Fin c → Prop) :
    SignedDAG (c + (f + a)) where
  pos i j := (graph guard).pos i j ∨ clockGuardEdge extra i j
  neg i j := (graph guard).neg i j ∨ clockGuardEdge extra i j

end ClockedLayout

end NPOracle
