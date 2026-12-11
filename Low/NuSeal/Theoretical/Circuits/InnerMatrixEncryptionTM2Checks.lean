import Theoretical.Circuits.InnerMatrixEncryptionTM2Resources

/-!
# Trust audit for the original raw-tape encryption machine

All listed facts are kernel-checked from explicit NAND syntax and real TM2
runs. No native_decide, admitted proof, arithmetic callback or custom axiom
is used in these modules. The sampler's exact original finite law is retained.
Uniform table/parameter generation and global QPT security remain separate.
-/
namespace NuSeal.InnerMatrixEncryptionCircuit
open InnerMatrixScheme

example (c : Config) (hc : c.Fits) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c) :
    (rawEncryptionCircuit c).eval (rawInput c pk b tape) = encryptPayload c pk b tape :=
  rawEncryptionCircuit_original c hc pk b tape

example (p : Compiler.Parameters) (pk : PublicKey (Config.ofCompiler p)) (b : Bool) :
    (FiniteRealLaw.uniform (EncryptionTape (Config.ofCompiler p))).map
      (machineCiphertext (Config.ofCompiler p) pk b) =
        ciphertextLaw (Config.ofCompiler p) pk b :=
  machineCiphertext_law _ (ofCompiler_fits p) pk b

#print axioms dotCircuit_cast
#print axioms dotCircuit_gates_le
#print axioms rawLength_eq
#print axioms rawEncryptionCircuit_original
#print axioms rawEncryptionCircuit_gates_le
#print axioms rawEncryptionCircuit_control_le
#print axioms rawEncryptionOutputsInTime
#print axioms compilerRawEncryptionOutputsInTime
#print axioms machineCiphertext_eq
#print axioms machineCiphertext_law
#print axioms machineCiphertext_jointLaw
#print axioms generatedRawEncryption_family_implementation

end NuSeal.InnerMatrixEncryptionCircuit
