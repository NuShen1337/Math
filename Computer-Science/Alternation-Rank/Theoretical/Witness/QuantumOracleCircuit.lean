import Theoretical.Witness.QuantumOracleCircuitModel
import Theoretical.Quantum.QuantumGateCircuit
import Theoretical.Machines.Core.ClockedVerifier
import Theoretical.Witness.LayerTrialBounds

namespace NPOracle.OracleDiagonal.QuantumOracleCircuit

open QuantumQuery.GateCircuit

variable {G V C : Type} {library : Library G} {wires : Nat}

theorem Layout.width_le (l : Layout wires) : l.width ≤ wires := by
  have fits := l.fits
  omega

theorem decodeAddress_length (bits : Bits wires) : (decodeAddress bits).length ≤ wires := by
  unfold decodeAddress
  split
  · simp
  · simp only [List.length_take]
    omega

theorem Stage.question_budget (verifiers : VerifierLibrary V C) (s : Stage library V wires)
    (bits : Bits s.layout.addressBits) :
    (s.question verifiers bits).budget = s.budget verifiers := by
  cases h : s.kind <;> simp [Stage.question, Stage.budget, h, LayerQuery.budget, ClockedVerifier.query]

theorem Stage.question_clock (verifiers : VerifierLibrary V C) (s : Stage library V wires)
    (bits : Bits s.layout.addressBits) :
    (s.question verifiers bits).clock ≤ s.clock verifiers := by
  cases h : s.kind <;> simp [Stage.question, Stage.clock, h, LayerQuery.clock, ClockedVerifier.query, decodeAddress_length]

theorem Stage.question_semantics (verifiers : VerifierLibrary V C) (s : Stage library V wires)
    (bits : Bits s.layout.addressBits) (O : Oracle) :
    (s.question verifiers bits).truth O ↔
      match s.kind with
      | .direct => O (decodeAddress bits) = true
      | .verifier code => ClockedVerifier.accepts (verifiers.step code) O
          (verifiers.space code s.layout.addressBits) (verifiers.time code s.layout.addressBits)
          (verifiers.initial code (decodeAddress bits)) := by
  cases h : s.kind with
  | direct => simp [Stage.question, h, LayerQuery.truth]
  | verifier code => simp [Stage.question, h, ClockedVerifier.query_truth]

theorem Program.start_unit (p : Program library V wires) : ‖p.start‖ = 1 := by
  have h := (eval_isometry p.prepare).dist_eq (EuclideanSpace.single p.input 1) 0
  rw [eval_zero, dist_zero_right, dist_zero_right] at h
  simpa [Program.start, EuclideanSpace.single, PiLp.norm_single] using h

private def Stage.batch (verifiers : VerifierLibrary V C) (s : Stage library V wires) :
    LayerBatch (Bits wires) where
  Label := Bits s.layout.addressBits
  Work := Bits (wires - (s.layout.width * s.layout.addressBits + s.layout.width))
  width := s.layout.width
  layout := s.layout.basis
  question := s.question verifiers
  budget := s.budget verifiers
  bounded := fun bits => (s.question_budget verifiers bits).le

noncomputable def Program.toTrial (verifiers : VerifierLibrary V C) (p : Program library V wires) :
    LayerTrial (Bits wires) where
  initial := p.start
  initial_unit := p.start_unit
  batch t := (p.stage t).batch verifiers
  post t := eval (p.stage t).gates
  post_isometry t := eval_isometry (p.stage t).gates
  post_zero t := eval_zero (p.stage t).gates
  output := p.read
  stages := p.stages.length
  clock := p.clock verifiers
  local_queries t ht bits := ((p.stage t).question_clock verifiers bits).trans
    (Finset.le_sup (f := fun i => (p.stage i).clock verifiers) (Finset.mem_range.mpr ht))
  direct t := (p.stage t).direct
  members t hd bits := by
    cases h : (p.stage t).kind with
    | direct => exact ⟨decodeAddress bits, by simp [Stage.batch, Stage.question, h]⟩
    | verifier code => simp [Stage.direct, h] at hd

theorem Program.toTrial_state (verifiers : VerifierLibrary V C) (p : Program library V wires)
    (t : Nat) (O : Oracle) : (p.toTrial verifiers).state t O = p.state verifiers t O := rfl

theorem Program.toTrial_score (verifiers : VerifierLibrary V C) (p : Program library V wires)
    (q : Nat) (O : Oracle) : (p.toTrial verifiers).score q O = p.score verifiers q O := rfl

theorem Program.toTrial_paidRounds (verifiers : VerifierLibrary V C) (p : Program library V wires) :
    (p.toTrial verifiers).paidRounds = p.paidRounds := by
  unfold LayerTrial.paidRounds Program.paidRounds
  change ((Finset.range p.stages.length).filter fun t => 0 < (p.toTrial verifiers).paidWidth t).card = _
  congr 1
  ext t
  rw [Finset.mem_filter, Finset.mem_filter]
  change (_ ∧ 0 < (if (p.stage t).direct then 0 else (p.stage t).layout.width)) ↔ _
  cases (p.stage t).direct <;> simp

/-- The translation uses the original oracle batches. The stage count,
widths, one-branch verifier budgets and output probabilities are preserved. -/
theorem realizes_trial (verifiers : VerifierLibrary V C) (p : Program library V wires) :
    ∃ trial : LayerTrial (Bits wires),
      trial.stages = p.stages.length ∧ trial.clock = p.clock verifiers ∧
      trial.paidRounds = p.paidRounds ∧
      (∀ t, (trial.batch t).width = (p.stage t).layout.width ∧
        (trial.batch t).budget = (p.stage t).budget verifiers) ∧
      ∀ q O, trial.score q O = p.score verifiers q O :=
  ⟨p.toTrial verifiers, rfl, rfl, p.toTrial_paidRounds verifiers, fun _ => ⟨rfl, rfl⟩, p.toTrial_score verifiers⟩

instance countableLayout (wires : Nat) : Countable (Layout wires) :=
  Function.Injective.countable (f := fun l : Layout wires => (l.width, l.addressBits, l.order)) (by
    rintro ⟨w₁, a₁, h₁, o₁⟩ ⟨w₂, a₂, h₂, o₂⟩ h
    obtain ⟨hw, ha, ho⟩ := Prod.mk.inj h |>.imp id Prod.mk.inj
    subst_vars
    rfl)

instance countableKind [Countable V] : Countable (QueryKind V) :=
  Function.Injective.countable (f := fun s : QueryKind V => match s with
    | .direct => (none : Option V)
    | .verifier code => some code) (by
      intro x y eq
      cases x <;> cases y <;> simp_all)

instance countableStage [Finite G] [Countable V] : Countable (Stage library V wires) :=
  Function.Injective.countable (f := fun s : Stage library V wires => (s.layout, s.kind, s.gates)) (by
    rintro ⟨a, u, g⟩ ⟨b, v, h⟩ eq
    obtain ⟨layout, kind, gates⟩ := Prod.mk.inj eq |>.imp id Prod.mk.inj
    subst_vars
    rfl)

instance countableProgram [Finite G] [Countable V] : Countable (Program library V wires) :=
  Function.Injective.countable (f := fun p : Program library V wires => (p.input, p.prepare, p.stages, p.output)) (by
    rintro ⟨i, a, b, w⟩ ⟨j, c, d, v⟩ eq
    obtain ⟨input, rest⟩ := Prod.mk.inj eq
    obtain ⟨prepare, rest⟩ := Prod.mk.inj rest
    obtain ⟨stages, output⟩ := Prod.mk.inj rest
    subst_vars
    rfl)

theorem circuitDescriptions_countable [Finite G] [Countable V] :
    Countable ((n : Nat) × Program library V n) := inferInstance

end NPOracle.OracleDiagonal.QuantumOracleCircuit
