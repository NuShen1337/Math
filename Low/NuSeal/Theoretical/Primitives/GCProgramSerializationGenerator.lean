import Theoretical.Primitives.GCProgramSerializationTemplate
import Theoretical.Source.SourceProgramSerializationTemplateGeneratorResources
import Theoretical.Source.SourceProgramSerializationRecordPadding
import Theoretical.Circuits.NandMachineFamilyResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Exact three-output garbling serialization by an ordinary bit machine

The dynamic word supplies masks, images, tags, selected tapes, and branch data.
A single fixed generator compacts the actual data-dependent syntax and emits
every bit of the original padded garbling descriptor. No circuit description
or precomputed receiver image is supplied for the guard branch.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.GCProgramSerialization
attribute [local irreducible] programTemplate
open NandArithmetic GarblingCircuit SourceProgramSerialization UniversalNand

/-- One output DAG retains its exact chronological program and output wire. -/
def outputGenerator {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (i : Fin 3) :
    Circuit data (perOutputLength a r k 2 fg cg) :=
  (((programTemplate d seed f c).mapOutput (fun _ : Fin 1 => i)).generator seed).comp
    (paddingGenerator (a*(1+r)+2) (programTemplate d seed f c).capacity
      (gateCapacity a k 2 fg cg))

/-- This is equality to the pre-existing compiler's serialized DAG, not its evaluation. -/
theorem outputGenerator_exact {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg)
    (x : Bits data) (i : Fin 3) :
    (outputGenerator d seed f c i).eval x =
      (optionCode f (d.program c x) i).serialize.bits := by
  rw [outputGenerator, Circuit.eval_comp, Template.generator_eval]
  simp only [Template.evalTemplate, Template.capacity, programTemplate_exact]
  have hc := ((programTemplate d seed f c).mapOutput (fun _ : Fin 1 => i)).evalTemplate_gates_le x
  simp only [Template.evalTemplate, Template.capacity, programTemplate_exact] at hc
  rw [paddingGenerator_encode _ _ _ hc (by
    simpa using programCircuit_gates_le f (liftOptionProgram (d.program c x)))]
  rfl

/-- Three descriptor bundles are concatenated in the original row-major order. -/
def triple {data q : Nat} (cs : Fin 3 → Circuit data q) : Circuit data (3*q) :=
  ((cs 0).fanout ((cs 1).fanout (cs 2))).mapOutput (fun j => ⟨j.val, by omega⟩)

@[simp] theorem triple_gates {data q : Nat} (cs : Fin 3 → Circuit data q) :
    (triple cs).gates = (cs 0).gates+(cs 1).gates+(cs 2).gates := by
  simp [triple]
  omega

@[simp] theorem triple_eval {data q : Nat} (cs : Fin 3 → Circuit data q)
    (x : Bits data) (i : Fin 3) (j : Fin q) :
    (triple cs).eval x (finProdFinEquiv (i,j)) = (cs i).eval x j := by
  fin_cases i <;>
    simp [triple, finProdFinEquiv, Fin.append, Fin.addCases]
  have h0 : ¬j.val+q*2 < q := by omega
  have h1 : ¬j.val+q*2-q < q := by omega
  simp only [dite_eq_right h0, dite_eq_right h1]
  congr 1
  apply Fin.ext
  simp
  omega

/-- A single graph chosen only from public controls, f, and C_KE. -/
def generator {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) :
    Circuit data (descriptionLength a r k 2 fg cg) :=
  triple (outputGenerator d seed f c)

/-- All three actual output DAGs, with original output-tied dead padding. -/
theorem generator_exact {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (x : Bits data) :
    (generator d seed f c).eval x = description (optionCode f (d.program c x)) := by
  funext p
  obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [generator, triple_eval, outputGenerator_exact]
  simp [description]

/-- Explicit polynomial in template size and public endpoint dimensions. -/
def generatorBound (n S cap target : Nat) : Nat :=
  3*(1000*(n+S+3)^6 + 3 + (2*target+1)*(n+target)*(5*cap+10))

theorem outputGenerator_gates_le {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (i : Fin 3) :
    (outputGenerator d seed f c i).gates ≤
      1000*(a*(1+r)+2+(programTemplate d seed f c).size+3)^6 + 3 +
      (2*gateCapacity a k 2 fg cg+1)*(a*(1+r)+2+gateCapacity a k 2 fg cg)*
      (5*(programTemplate d seed f c).capacity+10) := by
  have ht := Template.generator_gates_le seed
    ((programTemplate d seed f c).mapOutput (fun _ : Fin 1 => i))
  have hp := paddingGenerator_gates_le_polynomial (a*(1+r)+2)
    (programTemplate d seed f c).capacity (gateCapacity a k 2 fg cg)
  simp only [outputGenerator, Circuit.gates_comp]
  convert Nat.add_le_add ht hp using 1 ; simp only [Template.size]
  ring

theorem generator_gates_le {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) :
    (generator d seed f c).gates ≤ generatorBound (a*(1+r)+2)
      (programTemplate d seed f c).size (programTemplate d seed f c).capacity
      (gateCapacity a k 2 fg cg) := by
  have h0 := outputGenerator_gates_le d seed f c 0
  have h1 := outputGenerator_gates_le d seed f c 1
  have h2 := outputGenerator_gates_le d seed f c 2
  simp only [generator, triple_gates, generatorBound]
  omega

def machine {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) : Turing.FinTM2 :=
  NandTM2Framing.circuitMachine (generator d seed f c)

/-- The input is ordinary dynamic data; every serialized gate is produced during the run. -/
def outputs {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (x : Bits data) :
    Turing.TM2OutputsInTime (machine d seed f c) (List.ofFn x)
      (some (List.ofFn (description (optionCode f (d.program c x)))))
      (NandTM2Framing.totalClock (generator d seed f c)) := by
  have h := NandTM2Framing.outputsInExactTime (generator d seed f c) x
  rw [generator_exact] at h
  exact h

end NuSeal.GCProgramSerialization
