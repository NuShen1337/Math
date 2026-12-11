import Theoretical.Circuits.GarblingCircuitOption
import Theoretical.Circuits.KESelectorCircuitRelation

/-! # The actual canonical C_KE graph in the concrete garbling compiler -/
namespace NuSeal.GarblingCircuit
open KEStatementEncoding

/-- No unspecified graph correctness premise: the concrete relation/selector NAND
compiler supplies both the gate bound and canonical output theorem. -/
def keOptionCircuit (p : Layout) (κ : Nat) :
    OptionCircuit (KESelectorCircuit.inputs κ (KESelectorCircuit.witnessLength p))
      (KESelectorCircuit.gateCapacity p κ) :=
  optionCircuitOfGraph (KESelectorCircuit.boundedC_KE p κ)
    (KE.totalKEFunction (rawR_KE p)) (KESelectorCircuit.C_KE_eval p κ)

/-- The hgraph premise of the shared-query endpoint theorem is now a theorem
about the real NAND code accepted by the Option Bool garbling compiler. -/
@[simp] theorem keOptionCircuit_hgraph (p : Layout) (κ : Nat) :
    evaluateOption (keOptionCircuit p κ) = KE.totalKEFunction (rawR_KE p) :=
  optionCircuitOfGraph_evaluate _ _ _

/-- One actual circuit handles both baseline messages and every witness probe. -/
theorem keOptionCircuit_query (p : Layout) (κ : Nat)
    (w : Bits (KESelectorCircuit.witnessLength p)) (s : Bits κ)
    (q : KE.Query (KESelectorCircuit.witnessLength p)) :
    evaluateOption (keOptionCircuit p κ) (KE.joinInput w (KE.queryKnownInput s q)) =
      KE.queryOutput (rawR_KE p s) w q := by
  rw [keOptionCircuit_hgraph, KE.totalKEFunction_query]

/-- The concrete KE circuit is admissible input to the generated garbling compiler. -/
def keCompiler (p : Layout) (κ r k fg : Nat) (f : Bounded (1+r) k fg) :=
  optionCompiler (a := KESelectorCircuit.inputs κ (KESelectorCircuit.witnessLength p))
    (cg := KESelectorCircuit.gateCapacity p κ) f

end NuSeal.GarblingCircuit
