import Theoretical.Witness.LayerQueryModel

namespace NPOracle

namespace OracleDiagonal

/-- Bisection of the interval of integers starting at `lo` with size `2^q`. -/
def rankSearch (lo : Nat) : Nat → OracleDecision Nat Nat
  | 0 => .result lo
  | q + 1 => .ask (lo + 2 ^ q) (fun yes => rankSearch (if yes then lo + 2 ^ q else lo) q)

/-- The nondeterministic predicate for a threshold query uses a single
positive membership test after choosing the mark. -/
noncomputable def layerThreshold (q cut : Nat) (O : Oracle) : Bool :=
  @decide (cut = 0 ∨ cut < 2 ^ q ∧ ∃ j : Fin (2 ^ (4 * q)),
    O (address q (binaryTranscript q (cut - 1)) (binaryTranscript (4 * q) j.val)) = true)
    (Classical.propDecidable _)

/-- The threshold verifier chooses a (4q)-bit mark and tests one address. -/
def layerThresholdQuery (q cut : Nat) : LayerQuery :=
  .nondet
    (fun branch => (cut = 0 ∧ branch = []) ∨
      (cut < 2 ^ q ∧ ∃ j : Fin (2 ^ (4 * q)), branch =
        [(address q (binaryTranscript q (cut - 1)) (binaryTranscript (4 * q) j.val), true)]))
    1 (6 * q + 1)
    (by rintro br (⟨_, rfl⟩ | ⟨_, _, rfl⟩) <;> simp)
    (by
      rintro br (⟨_, rfl⟩ | ⟨_, j, rfl⟩) test htest
      · exact (List.not_mem_nil htest).elim
      · rcases List.mem_singleton.mp htest with rfl
        simp [address, List.length_ofFn]
        omega)

/-- The target is defined on every oracle by the same q-step bisection. -/
noncomputable def orderedLayerLabel (q : Nat) (O : Oracle) : Bool :=
  (rankSearch 0 q |>.eval (fun cut => layerThreshold q cut O)) % 2 == 1

end OracleDiagonal

end NPOracle
