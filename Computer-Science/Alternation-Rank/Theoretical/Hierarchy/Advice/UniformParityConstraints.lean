import Theoretical.Hierarchy.Advice.UniformLowerClock
import Theoretical.Hierarchy.Advice.RawParityAffineModel
import Theoretical.Hierarchy.Advice.RawParityFixedTopology

namespace NPOracle.RawParityWitnessVerifierTM

open BitEmit BoundedTM2 TodaExistential.Timed BinaryResidue.Uniform

def twoTapeVerifier : Verifier where
  tm := machine
  input := Equiv.refl Bool
  output := Equiv.refl Bool
  stackEnum := inferInstanceAs (Enumeration Stack)
  labelEnum := inferInstanceAs (Enumeration Label)
  regEnum := inferInstanceAs (Enumeration Register)
  symbolEnum := alphabetEnumeration
  labelEq := inferInstanceAs (DecidableEq Label)
  regEq := inferInstanceAs (DecidableEq Register)
  symbolEq := alphabetDecidableEq

variable {A : Type} {s : A → List Bool} {n cap offset : A → Nat}

private theorem initial_cell (hn : Counts s n) (ho : Counts s offset)
    (wire : ∀ a, Fin (n a) → Fin (n a + n a)) (eq : ∀ a j, (wire a j).val = offset a + j.val)
    (i : ∀ a, Fin (cap a)) (hi : Counts s (fun a => (i a).val)) (v : Option Bool) :
    Form s (fun _ => 0) (fun a => inputCell (wire a) (i a) v) := by
  unfold Form
  apply Writes.decideCases (hi.lt hn)
  · let B := {a // (i a).val < n a}
    let j := fun b : B => wire b.val ⟨(i b.val).val,b.property⟩
    have hj : Counts (fun b : B => s b.val) (fun b => (j b).val) :=
      Counts.same ((ho.add hi).reindex Subtype.val) fun b => (eq b.val ⟨(i b.val).val,b.property⟩).symm
    have atom := Form.input (Counts.constant _ 0) j hj
    cases v with
    | none =>
      exact (Writes.fixed _ [false,false,false]).eq fun b => by
        simp only [inputCell,dite_eq_left b.property]; rfl
    | some v =>
      cases v with
      | false =>
        exact Writes.eq (Form.neg atom) fun b => by
          simp only [inputCell,dite_eq_left b.property]; rfl
      | true =>
        exact Writes.eq atom fun b => by
          simp only [inputCell,dite_eq_left b.property]; rfl
  · exact (Writes.fixed _ [false,false,decide (v = none)]).eq fun b => by
      simp only [inputCell,dite_eq_right b.property]; rfl

theorem initial_writer (hn : Counts s n) :
    StateWriter s (fun _ => 0) (fun a => initialForm (n a)) := by
  constructor
  · intro l
    exact Form.literal (decide (some (Label.prepare .arity) = l))
  · intro v
    exact Form.literal (decide (({} : Register) = v))
  · intro k i hi z
    cases k with
    | prepare k =>
      cases k with
      | word =>
        exact initial_cell hn (Counts.constant s 0) (fun a j => j.castAdd (n a))
          (fun _ _ => (Nat.zero_add _).symm) i hi z
      | witness => exact initial_cell hn hn (fun a j => j.natAdd (n a)) (fun _ _ => rfl) i hi z
      | reversed | count => exact Form.literal (decide (none = z))
    | evaluate _ => exact Form.literal (decide (none = z))

theorem ticks_writer (hn : Counts s n) : Counts s (fun a => timeBound (n a)) := by
  let c := Counts.constant s
  have m := ((c 2).mul hn).add (c 1)
  exact ((((c 32).mul (m.mul m)).add ((c 5).mul hn)).add (c 8)).same fun a => by
    rw [timeBound,pow_two]

/-- All gate constraints of the actual parity verifier, obtained from its
input length. The fixed circuit topology and the output wire are generated
by the same finite machine for every length. -/
theorem parity_constraints_writer (hn : Counts s n) :
    GateRows s (fun a => parityConstraints (n a)) := by
  have ht := ticks_writer hn
  have hc : Counts s (fun a => capacity (n a)) :=
    (hn.add (ht.mul (Counts.constant s (machinePushBound machine)))).add (Counts.constant s 1)
  exact twoTapeVerifier.clock_constraints (hn.add hn) hc (fun _ => Nat.succ_pos _) ht
    (.evaluate .results) (some true) (fun a => initialForm (n a)) 2
    (fun a => initial_form_size (n a)) (fun _ u _ src => initial_writer (hn.pull u src))

end NPOracle.RawParityWitnessVerifierTM
