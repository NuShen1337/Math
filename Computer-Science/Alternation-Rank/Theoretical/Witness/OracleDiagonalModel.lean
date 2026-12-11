import Paper.DecisionModel

namespace NPOracle

namespace OracleDiagonal

abbrev Word := List Bool
abbrev Oracle := Word → Bool

def AgreesThrough (bound : Nat) (left right : Oracle) : Prop :=
  ∀ w, w.length ≤ bound → left w = right w

def LengthLocal {α : Type} (bound : Nat) (f : Oracle → α) : Prop :=
  ∀ left right, AgreesThrough bound left right → f left = f right

structure TrialFamily where
  clock : Nat → Nat → Nat
  score : Nat → Nat → Oracle → ℝ
  local_score : ∀ m q, LengthLocal (clock m q) (score m q)

def FailuresOnFreshLayers (family : TrialFamily) (target : ℝ) : Prop :=
  ∀ m floor (bg : Oracle), ∃ q > floor, ∃ patch : Oracle,
    AgreesThrough floor bg patch ∧ family.score m q patch < target

def layer : Word → Nat
  | true :: tail => layer tail + 1
  | _ => 0

/-- A prefix-free length tag, followed by a label and its mark. A layer
parameter q uses q label bits and 4q mark bits. -/
def address (q : Nat) (label : Transcript q) (mark : Transcript (4 * q)) : Word :=
  List.replicate q true ++ false :: (List.ofFn label ++ List.ofFn mark)

def install (q : Nat) (bg payload : Oracle) : Oracle :=
  fun w => if layer w = q then payload w else bg w

noncomputable def witnessPayload {labels marks : Nat} (q : Nat)
    (active : Fin labels → Prop) (z : Witnesses labels marks) : Oracle :=
  fun w => @decide (∃ i, active i ∧
    w = address q (binaryTranscript q i.val) (binaryTranscript (4 * q) (z i).val))
    (Classical.propDecidable _)

end OracleDiagonal

end NPOracle
