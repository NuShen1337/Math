import Theoretical.Hierarchy.Advice.UniformLowerConstraints
import Theoretical.Hierarchy.Toda.TodaGateWriter

namespace NPOracle.TodaExistential.Timed.Verifier

open BitEmit ThresholdEncoding BoundedTM2 LayeredBooleanCircuit LocalArithmetization
  LocalArithmetization.BoundedFanInCompiler BinaryResidue.Uniform

attribute [local instance] stackEnum labelEnum regEnum symbolEnum labelEq regEq symbolEq

variable (V : Verifier) {A : Type} {s : A → List Bool} {n cap ticks : A → Nat}

theorem clock_formula (hn : Counts s n) (hc : Counts s cap) (pos : ∀ a, 0 < cap a)
    (initial : ∀ a, ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ (cap a) (Fin (n a)))
    (out : ∀ a, ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ (cap a)) (ticks : A → Nat)
    (writer : StateWriter s (fun _ => 0) initial)
    (i : ∀ a, Fin (clockCircuit V.tm.m (ticks a) (initial a) (out a)).gateCount)
    (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => encodeFormula ((clockCircuit V.tm.m (ticks a) (initial a) (out a)).gate (i a))) := by
  have width := V.slots_count hc
  have time := hi.div width
  have slot := hi.mod width
  have base := hn.add (width.mul (time.sub (Counts.constant _ 1)))
  have update := StateWriter.step hc pos V.tm.m (V.input_writer hc base)
  have gates := Writes.branch (time.lt (Counts.constant _ 1))
    ((writer.access hc pos).get _ slot) ((update.access hc pos).get _ slot)
  refine gates.eq fun a => ?_
  rw [← V.clock_gate_at]
  simp only [clockGateCode,decide_eq_true_eq]

theorem clock_size {m c : Nat} (init : ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ c (Fin m))
    (out : ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ c) (time l : Nat) (small : init.SizeBound l) :
    ∀ i, ((clockCircuit V.tm.m time init out).gate i).size ≤ max l (stepSizeBound V.tm.m 1) := by
  have hl : (stateInputs (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ) c).SizeBound 1 :=
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  have hs := compile_step_size V.tm.m (stateInputs c) 1 le_rfl hl
  exact all_gate_sizes (fun j => indexedForm init (bitAt j)) (stepRules V.tm.m)
    (bitAddress out) _ (fun j => (indexed_form_size small (bitAt j)).trans (le_max_left _ _))
    (fun j => (indexed_form_size hs (bitAt j)).trans (le_max_right _ _))

theorem clock_constraints (hn : Counts s n) (hc : Counts s cap) (pos : ∀ a, 0 < cap a)
    (ht : Counts s ticks) (k : V.tm.K) (value : Option (V.tm.Γ k))
    (initial : ∀ a, ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ (cap a) (Fin (n a)))
    (l : Nat) (small : ∀ a, (initial a).SizeBound l)
    (writer : ∀ (B : Type) (u : B → A) (t : B → List Bool), Writes t (fun b => s (u b)) →
      StateWriter t (fun _ => 0) (fun b => initial (u b))) :
    GateRows s (fun a => (lowerCircuit (clockCircuit V.tm.m (ticks a) (initial a)
      (.inr (.inr ⟨k,⟨0,pos a⟩,value⟩)))).constraints) := by
  let out := fun a => (.inr (.inr ⟨k,⟨0,pos a⟩,value⟩) :
    ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ (cap a))
  let C := fun a => clockCircuit V.tm.m (ticks a) (initial a) (out a)
  let m := fun a => (C a).gateCount
  have width := V.slots_count hc
  have count : Counts s m := (ht.add (Counts.constant _ 1)).mul width
  apply UniformLower.constraints hn C count (max l (stepSizeBound V.tm.m 1))
    (fun a => V.clock_size (initial a) (out a) (ticks a) l (small a))
  · have data := writer (Rows m) Sigma.fst (rowInput s m) ((Writes.input s).row m)
    exact V.clock_formula (hn.row m) (hc.row m) (fun z => pos z.1)
      (fun z => initial z.1) (fun z => out z.1) (fun z => ticks z.1) data
      (fun z => z.2) (Counts.column s m)
  · obtain ⟨a,b,c,h⟩ := V.cell_address k value
    have addr : Counts s (fun z => (bitAddress (out z)).val) := by
      refine ((Counts.constant s a).add (hc.mul (Counts.constant s b))).same fun z => ?_
      simp only [out,h,Nat.zero_mul,Nat.add_zero]
    exact hn.add (addr.add (width.mul ht))

end NPOracle.TodaExistential.Timed.Verifier
