import Theoretical.Primitives.Interfaces.EncodedOriginalNativeIOData
import Theoretical.Primitives.Interfaces.EncodedOriginalNativeRoles
import Theoretical.Transfer.RoleCapacityFraming
import Theoretical.Primitives.GCProgramSerializationGenerated

/-! Honest, noncircular capacity choices for one standard native iO format.
The source role is chosen solely from the original source arity/capacity.
After that source algorithm and its evaluator graph are fixed, the gc role
uses only that graph and the actual image-OT code dimensions. No theorem here
accepts H, a fresh decoder, an accuracy threshold, a test budget or good indices.
These are witnesses for choosing roles, not replacements for previously fixed roles. -/
noncomputable section

namespace NuSeal.EncodedOriginalNativeIOBounds.IOFamily
open UniversalNand

/-- The preset native circuit envelope is fixed before any source/evaluator or
later GC construction. The supplied Obf remains the actual classical algorithm;
its security and perfect functionality are separate original premises. -/
def standard {codeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*descriptionBits (lam+1) (lam+3)) codeWidth)
    (hpolynomial : ClassicalOracleBackend.PolynomialFamily obfuscate) : IOFamily where
  nativeInputs lam := lam+1
  nativeGates lam := lam+3
  nativeCodeWidth := codeWidth
  seed lam := ⟨0, by omega⟩
  three_le_gates lam := by omega
  obfuscate := obfuscate
  polynomial := hpolynomial

end NuSeal.EncodedOriginalNativeIOBounds.IOFamily

namespace NuSeal.EncodedOriginalNativeIOCapacity
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles
open EncodedOriginalQuantumPrograms WrapperResources

/-- This role is fixed before the source obfuscator output, its evaluator,
Comp, image OT, every attacker, and every runtime source instance. -/
theorem sourceRole_exists :
    ∃ role : Nat → Nat,
      PolynomiallyBounded role ∧
      (∀ N, N ≤ role N) ∧
      (∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ role N+1 ∧
        3+SourceProgramSerialization.sourceFamilyCapacity N ≤ role N+3) ∧
      ∃ D cutoff : Nat, 1 ≤ D ∧ ∀ N, cutoff ≤ N → role N ≤ N^D :=
  RoleCapacityBudgets.exists_native_framing_role
    SourceProgramSerialization.sourceFamilyLength SourceProgramSerialization.sourceFamilyCapacity
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded

/-- Actual GC ordinary input width after pin closure; all component budgets
are honest graph/image-OT data, independent of attack or testing resources. -/
theorem gcInputs_polynomiallyBounded
    {s a m r : Nat → Nat} (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun N =>
      ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N) * (1+r N)) := by
  have hp := EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm
  have ha := GCProgramSerialization.Concrete.generated_arity_polynomiallyBounded
    s a m (fun N => payloadWidth (g N) N) g hm hp
  exact polynomiallyBounded_mul ha (polynomiallyBounded_add (polynomiallyBounded_const 1) hr)

/-- Actual per-output GC NAND capacity, including the original C_KE graph.
The additional three pin-closure gates are charged by the framing role theorem. -/
theorem gcGates_polynomiallyBounded
    {s a m k fg : Nat → Nat} (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg) :
    PolynomiallyBounded (fun N => GarblingCircuit.gateCapacity
      (ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N)) (k N) 2 (fg N)
      (ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N))) := by
  have hp := EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm
  have ha := GCProgramSerialization.Concrete.generated_arity_polynomiallyBounded
    s a m (fun N => payloadWidth (g N) N) g hm hp
  have hc := GCProgramSerialization.Concrete.generated_capacity_polynomiallyBounded
    s a m (fun N => payloadWidth (g N) N) g hm hp
  exact GCProgramSerialization.gateCapacity_polynomiallyBounded
    (fun N => ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N)) k fg
    (fun N => ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N)) ha hk hfg hc

/-- The GC role is chosen only after the fixed source evaluator/Comp and actual
image-OT role are known. The old source role/native envelope is not changed. -/
theorem gcRole_exists
    {s a m : Nat → Nat} (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (ot : OTFamily) (imageRole : Nat → Nat)
    (himageRole : PolynomiallyBounded imageRole) :
    ∃ role : Nat → Nat,
      PolynomiallyBounded role ∧
      (∀ N, N ≤ role N) ∧
      (∀ N,
        ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N) *
          (1+ot.receiverTape (imageRole N)) ≤ role N+1 ∧
        3+GarblingCircuit.gateCapacity
          (ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N))
          (ot.keyWidth (imageRole N)) 2 (ot.programs (imageRole N)).firstCircuit.gates
          (ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N)) ≤ role N+3) ∧
      ∃ D cutoff : Nat, 1 ≤ D ∧ ∀ N, cutoff ≤ N → role N ≤ N^D := by
  apply RoleCapacityBudgets.exists_native_framing_role
  · exact gcInputs_polynomiallyBounded g hm
      (polynomiallyBounded_comp ot.receiverTape_poly himageRole)
  · exact gcGates_polynomiallyBounded g hm
      (polynomiallyBounded_comp ot.keyWidth_poly himageRole)
      (polynomiallyBounded_comp ot.firstGates_poly himageRole)

/-- The source fits obtained above are literally fits for the chosen real
standard native Obf, not a hypothetical independent native dimension family. -/
theorem sourceRole_standard_exists {codeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) codeWidth)
    (hpolynomial : ClassicalOracleBackend.PolynomialFamily obfuscate) :
    ∃ role : Nat → Nat,
      PolynomiallyBounded role ∧ (∀ N, N ≤ role N) ∧
      (∀ N, SourceProgramSerialization.sourceFamilyLength N ≤
          (IOFamily.standard obfuscate hpolynomial).nativeInputs (role N) ∧
        3+SourceProgramSerialization.sourceFamilyCapacity N ≤
          (IOFamily.standard obfuscate hpolynomial).nativeGates (role N)) ∧
      ∃ D cutoff : Nat, 1 ≤ D ∧ ∀ N, cutoff ≤ N → role N ≤ N^D :=
  sourceRole_exists

/-- Same native format at the later GC role. No width of gcIO output feeds
back into the earlier source role, source evaluator or compiler capacity. -/
theorem gcRole_standard_exists {codeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) codeWidth)
    (hpolynomial : ClassicalOracleBackend.PolynomialFamily obfuscate)
    {s a m : Nat → Nat} (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (ot : OTFamily) (imageRole : Nat → Nat)
    (himageRole : PolynomiallyBounded imageRole) :
    ∃ role : Nat → Nat,
      PolynomiallyBounded role ∧ (∀ N, N ≤ role N) ∧
      (∀ N,
        ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N) *
          (1+ot.receiverTape (imageRole N)) ≤
            (IOFamily.standard obfuscate hpolynomial).nativeInputs (role N) ∧
        3+GarblingCircuit.gateCapacity
          (ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N))
          (ot.keyWidth (imageRole N)) 2 (ot.programs (imageRole N)).firstCircuit.gates
          (ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N)) ≤
            (IOFamily.standard obfuscate hpolynomial).nativeGates (role N)) ∧
      ∃ D cutoff : Nat, 1 ≤ D ∧ ∀ N, cutoff ≤ N → role N ≤ N^D :=
  gcRole_exists g hm ot imageRole himageRole

end NuSeal.EncodedOriginalNativeIOCapacity

#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.standard
#print axioms NuSeal.EncodedOriginalNativeIOCapacity.sourceRole_exists
#print axioms NuSeal.EncodedOriginalNativeIOCapacity.gcInputs_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalNativeIOCapacity.gcGates_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalNativeIOCapacity.gcRole_exists
#print axioms NuSeal.EncodedOriginalNativeIOCapacity.sourceRole_standard_exists
#print axioms NuSeal.EncodedOriginalNativeIOCapacity.gcRole_standard_exists
