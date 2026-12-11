import Theoretical.CCA2.Games.NativeCCAFrontend

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Pathwise equivalence of the actual guarded wire frontend and both the
table and real Interaction experiments, including retained public history.
This layer does not assert that an arbitrary oracle law is efficiently
implemented. Native implementations are separately constructed NAND programs.
-/
namespace NuSeal.NativeCCA.Frontend
open EncodedOracleDAG ClassicalOracleBackend

theorem runTable_compile {p c ell t n w q d : Nat} {R : Type*} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c)
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : Option (FrontendCodec.Cipher ell c t))
    (program : Program (Sig base ell t) n w) (input : Bits n)
    (next : Bits w → IP base ell t R q d) (seeds : List (Bits ell)) :
    Interaction.runTable enc o challenge (compile program input next) seeds =
      let pre := run o (Interaction.tableOracle enc o challenge) program input seeds
      Interaction.runTable enc o challenge (next pre.1) pre.2 := by
  induction program generalizing q d seeds with
  | inputs => simp only [compile,InteractionBudget.runTable_cast,run]
  | const prev bit ih => exact ih _ seeds
  | nand prev left right ih => exact ih _ seeds
  | oracle prev op args enable ih =>
    cases op with
    | inl op =>
      simp only [compile,InteractionBudget.runTable_cast,ih,run]
      cases h : (run o (Interaction.tableOracle enc o challenge) prev input seeds).1 enable <;>
        simp only [Bool.false_eq_true,↓reduceIte,
          InteractionBudget.runTable_cast,InteractionBudget.runTable_pad,Interaction.runTable]
    | inr unused =>
      simp only [compile,InteractionBudget.runTable_cast,ih,run]
      cases h : (run o (Interaction.tableOracle enc o challenge) prev input seeds).1 enable <;>
        simp only [Bool.false_eq_true,↓reduceIte,
          InteractionBudget.runTable_cast,InteractionBudget.runTable_pad,Interaction.runTable]

theorem runReal_compile {p c ell t n w q d : Nat} {R : Type*} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : Option (FrontendCodec.Cipher ell c t))
    (program : Program (Sig base ell t) n w) (input : Bits n)
    (next : Bits w → IP base ell t R q d) (seeds : List (Bits ell)) :
    Interaction.runReal enc dec o challenge (compile program input next) seeds =
      let pre := run o (fun _ => decryptionOracle enc dec o challenge) program input seeds
      Interaction.runReal enc dec o challenge (next pre.1) pre.2 := by
  induction program generalizing q d seeds with
  | inputs => simp only [compile,InteractionBudget.runReal_cast,run]
  | const prev bit ih => exact ih _ seeds
  | nand prev left right ih => exact ih _ seeds
  | oracle prev op args enable ih =>
    cases op with
    | inl op =>
      simp only [compile,InteractionBudget.runReal_cast,ih,run]
      cases h : (run o (fun _ => decryptionOracle enc dec o challenge) prev input seeds).1 enable <;>
        simp only [Bool.false_eq_true,↓reduceIte,
          InteractionBudget.runReal_cast,InteractionBudget.runReal_pad,Interaction.runReal]
    | inr unused =>
      simp only [compile,InteractionBudget.runReal_cast,ih,run]
      cases h : (run o (fun _ => decryptionOracle enc dec o challenge) prev input seeds).1 enable <;>
        simp only [Bool.false_eq_true,↓reduceIte,
          InteractionBudget.runReal_cast,InteractionBudget.runReal_pad,Interaction.runReal]

def circuit {p c ell t n m : Nat} {base : Primitive (p+1) c}
    (source : Circuit (Sig base ell t) n m) (input : Bits n) :
    IP base ell t (Bits m) (publicCalls source.program) (decryptCalls source.program) :=
  InteractionBudget.cast (by omega) (by omega)
    (compile source.program input (fun wires => .done (wires ∘ source.output)) (q := 0) (d := 0))

theorem runTable_circuit {p c ell t n m : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c)
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : Option (FrontendCodec.Cipher ell c t))
    (source : Circuit (Sig base ell t) n m) (input : Bits n) (seeds : List (Bits ell)) :
    Interaction.runTable enc o challenge (circuit source input) seeds =
      let pre := run o (Interaction.tableOracle enc o challenge) source.program input seeds
      (pre.1 ∘ source.output,pre.2) := by
  simp only [circuit,InteractionBudget.runTable_cast,runTable_compile,Interaction.runTable]

theorem runReal_circuit {p c ell t n m : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : Option (FrontendCodec.Cipher ell c t))
    (source : Circuit (Sig base ell t) n m) (input : Bits n) (seeds : List (Bits ell)) :
    Interaction.runReal enc dec o challenge (circuit source input) seeds =
      let pre := run o (fun _ => decryptionOracle enc dec o challenge) source.program input seeds
      (pre.1 ∘ source.output,pre.2) := by
  simp only [circuit,InteractionBudget.runReal_cast,runReal_compile,Interaction.runReal]

end NuSeal.NativeCCA.Frontend
