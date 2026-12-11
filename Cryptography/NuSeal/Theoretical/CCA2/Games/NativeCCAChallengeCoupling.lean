import Theoretical.CCA2.Sampling.NativeCCAReprogram

/-! Exact challenge programming for the concrete two-stage table hybrid.
An independent row is programmed using the common first-stage message.
Its bijective encoding makes the programmed full oracle uniform even when
that message depends on the old oracle. On no public target-seed hit, both
first-stage messages and complete challenge packets agree pointwise.
-/
namespace NuSeal.NativeCCA.ChallengeCoupling
open FiniteRealLaw Interaction InteractionLazy TwoStageLazy Reprogram

abbrev Data (Tape Tag : Type*) := Tape × (Tag × Bool × Tag) × Tag

def encode {Tape Tag : Type*} (message : Bool) (row : Bundle Tape Tag) : Data Tape Tag :=
  let masked := message ^^ row.2.2.1
  (row.1,(row.2.1,masked,row.2.2.2 masked),row.2.2.2 (!masked))

def decode {Tape Tag : Type*} (message : Bool) (data : Data Tape Tag) : Bundle Tape Tag :=
  programRow data.1 data.2.1 data.2.2 message

theorem encode_decode {Tape Tag : Type*} (message : Bool) (data : Data Tape Tag) :
    encode message (decode message data) = data := by
  rcases data with ⟨tape,⟨confirmation,masked,tag⟩,hidden⟩
  cases message <;> cases masked <;> simp [encode,decode,programRow]

theorem decode_encode {Tape Tag : Type*} (message : Bool) (row : Bundle Tape Tag) :
    decode message (encode message row) = row := by
  rcases row with ⟨tape,confirmation,pad,auth⟩
  cases message <;> cases pad <;> simp [encode,decode,programRow]
  all_goals funext b; cases b <;> rfl

def rowEquiv (Tape Tag : Type*) (message : Bool) : Data Tape Tag ≃ Bundle Tape Tag where
  toFun := decode message
  invFun := encode message
  left_inv := encode_decode message
  right_inv := decode_encode message

theorem uniform_program_row {Tape Tag : Type*} [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag] (message : Bool) :
    (uniform (Data Tape Tag)).map (decode message) = uniform (Bundle Tape Tag) :=
  uniform_map_equivalence (rowEquiv Tape Tag message)

variable {Seed Tape Core Tag : Type*} [Fintype Seed] [DecidableEq Seed]
  [Fintype Tape] [Fintype Tag] [Nonempty Tape] [Nonempty Tag]

noncomputable def couplingLaw : FiniteRealLaw ((Seed → Bundle Tape Tag) × Data Tape Tag) :=
  (uniform (Seed → Bundle Tape Tag)).joint (fun _ => uniform (Data Tape Tag))

def program (star : Seed) (message : (Seed → Bundle Tape Tag) → Bool)
    (pair : (Seed → Bundle Tape Tag) × Data Tape Tag) : Seed → Bundle Tape Tag :=
  Function.update pair.1 star (decode (message pair.1) pair.2)

/-- No freshness premise: the programmed full function has the exact uniform
law even for an arbitrary old-oracle-dependent message. Freshness is needed
only for execution agreement, established separately by the no-hit theorem. -/
theorem programmed_oracle_law (star : Seed) (message : (Seed → Bundle Tape Tag) → Bool) :
    couplingLaw.map (program star message) = uniform (Seed → Bundle Tape Tag) := by
  apply eq_of_expect_eq
  intro test
  simp only [couplingLaw,expect_map,expect_joint,program]
  have hp : ∀ full : Seed → Bundle Tape Tag,
      (uniform (Data Tape Tag)).expect (fun data =>
        test (Function.update full star (decode (message full) data))) =
      (uniform (Bundle Tape Tag)).expect (fun row => test (Function.update full star row)) := by
    intro full
    have h := congrArg (fun law : FiniteRealLaw (Bundle Tape Tag) =>
      law.expect (fun row => test (Function.update full star row))) (uniform_program_row (message full))
    simpa only [expect_map] using h
  simp_rw [hp]
  rw [uniform_pi,FiniteRealLaw.expect_comm]
  exact OrientedSampler.Experiment.independent_resample_coordinate (uniform (Bundle Tape Tag)) star test

theorem completion_uniform_empty :
    ResidualOracle.completion (uniform (Bundle Tape Tag))
      (LazyOracle.empty : LazyOracle.Cache Seed (Bundle Tape Tag)) =
      uniform (Seed → Bundle Tape Tag) := by
  apply eq_of_expect_eq
  intro test
  have hfill : ResidualOracle.fill (LazyOracle.empty : LazyOracle.Cache Seed (Bundle Tape Tag)) = id := by
    funext full seed
    rfl
  simp only [ResidualOracle.completion,expect_map,hfill,id_eq]
  rw [← uniform_pi]

theorem data_law : uniform (Data Tape Tag) =
    (uniform Tape).joint (fun _ => (uniform (Tag × Bool × Tag)).joint (fun _ => uniform Tag)) := by
  rw [uniform_prod,uniform_prod]

/-- The extra hidden authentication value is absent from the common view.
Integrating it out leaves independent challenge tape, header and oracle. -/
theorem common_expect (test : (Seed → Bundle Tape Tag) → Tape → (Tag × Bool × Tag) → ℝ) :
    (couplingLaw (Seed := Seed)).expect (fun pair => test pair.1 pair.2.1 pair.2.2.1) =
      (uniform Tape).expect (fun tape => (uniform (Tag × Bool × Tag)).expect fun header =>
        (uniform (Seed → Bundle Tape Tag)).expect fun full => test full tape header) := by
  simp only [couplingLaw,expect_joint]
  simp_rw [data_law,expect_joint,expect_const]
  rw [FiniteRealLaw.expect_comm (uniform (Seed → Bundle Tape Tag)) (uniform Tape)]
  apply expect_congr
  intro tape
  exact FiniteRealLaw.expect_comm _ _ _

variable [DecidableEq Core] [DecidableEq Tag]

/-- Acceptance gap between the honest-challenge table game and the common
supplied-packet simulator, bounded by the latter's own public seed-hit event.
This is an unconditional finite probability inequality for the actual games.
Real decryption versus table decryption is the separate monitored step. -/
theorem honest_table_common_gap {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    |(uniform (Seed → Bundle Tape Tag)).prob
        (fun full => (runTableCCA enc (oracles full) star branch first second).1 = true) -
      (couplingLaw (Seed := Seed) (Tape := Tape) (Tag := Tag)).prob
        (fun pair => (fixedChallengeRun enc (oracles pair.1)
          (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) first second).1 = true)| ≤
      (couplingLaw (Seed := Seed) (Tape := Tape) (Tag := Tag)).prob
        (fun pair => star ∈ (fixedChallengeRun enc (oracles pair.1)
          (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) first second).2) := by
  let message : (Seed → Bundle Tape Tag) → Bool :=
    fun full => chosen branch (runTable enc (oracles full) none first []).1.1
  let actual := fun pair : (Seed → Bundle Tape Tag) × Data Tape Tag =>
    (runTableCCA enc (oracles (program star message pair)) star branch first second).1
  let common := fun pair : (Seed → Bundle Tape Tag) × Data Tape Tag =>
    (fixedChallengeRun enc (oracles pair.1)
      (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) first second).1
  let bad := fun pair : (Seed → Bundle Tape Tag) × Data Tape Tag =>
    star ∈ (fixedChallengeRun enc (oracles pair.1)
      (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) first second).2
  have he : ∀ pair, ¬ bad pair → actual pair = common pair := by
    intro pair hno
    exact congrArg Prod.fst (honest_table_equals_common_without_hit enc pair.1 star branch
      pair.2.1 pair.2.2.1 pair.2.2.2 first second hno)
  have h := coupled_acceptance_gap couplingLaw actual common bad he
  have ha : couplingLaw.prob (fun pair => actual pair = true) =
      (uniform (Seed → Bundle Tape Tag)).prob
        (fun full => (runTableCCA enc (oracles full) star branch first second).1 = true) := by
    have hp := congrArg (fun law : FiniteRealLaw (Seed → Bundle Tape Tag) => law.prob
      (fun full => (runTableCCA enc (oracles full) star branch first second).1 = true))
      (programmed_oracle_law star message)
    simpa only [prob_map] using hp
  rw [ha] at h
  exact h

/-- The hit probability in the challenge coupling is exactly that of the
implemented sparse collector, also after mixing adversary random contexts.
The fresh encryption tape is sampled independently outside that collector. -/
theorem common_hit_is_concrete_collector {State Context : Type*} [Fintype Context]
    {q0 d0 q1 d1 : Nat} (context : FiniteRealLaw Context)
    (enc : Seed → Tape → Core) (star : Seed) (fallback : Bundle Tape Tag)
    (first : Context → Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : Context → State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    (context.joint (fun _ => couplingLaw (Seed := Seed) (Tape := Tape) (Tag := Tag))).prob
      (fun pair => star ∈ (fixedChallengeRun enc (oracles pair.2.1)
        (ConcreteCollector.packet (enc star pair.2.2.1) pair.2.2.2.1)
        (first pair.1) (second pair.1)).2) =
    (uniform Tape).expect (fun tape =>
      (ConcreteCollector.collector context (uniform (Bundle Tape Tag))
        (uniform (Tag × Bool × Tag)) enc fallback first second (enc star tape)).prob
          (fun queries => ListCPA.Contains queries star)) := by
  rw [prob_joint]
  have hp : ∀ ctx, (couplingLaw (Seed := Seed) (Tape := Tape) (Tag := Tag)).prob
      (fun pair => star ∈ (fixedChallengeRun enc (oracles pair.1)
        (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) (first ctx) (second ctx)).2) =
      (uniform Tape).expect (fun tape => (uniform (Tag × Bool × Tag)).expect fun header =>
        (uniform (Seed → Bundle Tape Tag)).prob fun full =>
          star ∈ (fixedChallengeRun enc (oracles full)
            (ConcreteCollector.packet (enc star tape) header) (first ctx) (second ctx)).2) := by
    intro ctx
    unfold prob
    have h := common_expect (fun full tape header =>
      FiniteRealLaw.indicator (fun f => star ∈ (fixedChallengeRun enc (oracles f)
        (ConcreteCollector.packet (enc star tape) header) (first ctx) (second ctx)).2) full)
    convert h using 1
    apply expect_congr
    intro pair
    unfold FiniteRealLaw.indicator
    rfl
  simp_rw [hp]
  rw [FiniteRealLaw.expect_comm context (uniform Tape)]
  apply expect_congr
  intro tape
  rw [ConcreteCollector.collector_hit_probability,completion_uniform_empty]

end NuSeal.NativeCCA.ChallengeCoupling
