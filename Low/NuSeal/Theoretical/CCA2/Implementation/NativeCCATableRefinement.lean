import Theoretical.CCA2.Implementation.NativeCCATableCircuit

set_option backward.isDefEq.respectTransparency false

/-! Connect the actual public table-decoder to the existing CCA experiment.
This component takes cached public re-encryptions, not a secret decoder.
Constructing those cached rows with C's actual four-domain transitions remains
an enclosing-simulator obligation; no implementation of arbitrary enc is assumed.
-/
namespace NuSeal.NativeCCA.TableRefinement
open PriorityCircuit TableLogic TableWiring FiniteRealLaw WrapperResources

theorem primitive_source_run {Seed Tape : Type*} {c t q : Nat}
    (enc : Seed → Tape → Bits c) (o : Oracles Seed Tape (Bits t))
    (seeds : Fin q → Seed) (phase : Bool) (cipher challenge : Cipher c t) (tape : Bits 1) :
    (TableCircuit.primitive c t q).run
      (TableWiring.input true phase cipher challenge (fun i => sourceRow enc o (seeds i))) tape =
      encodeReply (Interaction.tableOracle enc o (if phase then some challenge else none)
        (List.ofFn seeds).reverse cipher) := by
  rw [TableCircuit.primitive_encoded_run]
  have hr : (List.ofFn (fun i => sourceRow enc o (seeds i))).reverse =
      (List.ofFn seeds).reverse.map (sourceRow enc o) := by
    simp [List.map_reverse,List.map_ofFn,Function.comp_def]
  rw [hr,decrypt_source]

/-- Physical code/control and execution time are bounded by one index-wide
polynomial for every input, every malformed/conflicting history and either
constant-synthesis bit. This is a measured native execution certificate. -/
theorem physical_table_family (c t q : Nat → Nat)
    (hc : PolynomiallyBounded c) (ht : PolynomiallyBounded t) (hq : PolynomiallyBounded q) :
    ∃ bound : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (TableCircuit.primitive (c N) (t N) (q N)).circuit).length ≤ bound.eval N ∧
      ∀ x : Bits (dataWidth (c N) (t N) (q N)), ∀ tape : Bits 1,
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (TableCircuit.primitive (c N) (t N) (q N)).circuit)
          (List.ofFn (Fin.append x tape))
          (some (List.ofFn (encodeReply
            (TableLogic.decrypt (decodeInput x).enabled (decodeInput x).phase
              (decodeInput x).challenge (decodeInput x).cipher (List.ofFn (decodeInput x).rows).reverse))))
          (bound.eval N)) := by
  obtain ⟨bound,h⟩ := (TableCircuit.polynomial_table_family c t q hc ht hq).physical
  refine ⟨bound,fun N => ⟨(h N).1,?_⟩⟩
  intro x tape
  have hp := (h N).2 x tape
  rw [TableCircuit.primitive_run_all] at hp
  exact hp

end NuSeal.NativeCCA.TableRefinement
