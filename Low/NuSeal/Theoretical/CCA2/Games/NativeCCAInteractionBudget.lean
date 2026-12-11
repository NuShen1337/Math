import Theoretical.CCA2.Games.NativeCCAInteraction

/-! Budget-only casts and padding for the actual frontend compiler.
Padding adds no queries, outputs or events; its concrete execution is identical.
-/
namespace NuSeal.NativeCCA.InteractionBudget
open Interaction

variable {Seed Tape Core Tag R : Type*}

def cast {q d q' d' : Nat} (hq : q=q') (hd : d=d')
    (program : Program Seed Tape Core Tag R q d) : Program Seed Tape Core Tag R q' d' := hq ▸ hd ▸ program

def pad {q d : Nat} (extraQ extraD : Nat) (program : Program Seed Tape Core Tag R q d) :
    Program Seed Tape Core Tag R (extraQ+q) (extraD+d) :=
  match program with
  | .done result => .done result
  | .publicQuery req next => cast (by omega) rfl (.publicQuery req (fun reply => pad extraQ extraD (next reply)))
  | .decryptQuery cipher next => cast rfl (by omega) (.decryptQuery cipher (fun reply => pad extraQ extraD (next reply)))

variable [DecidableEq Core] [DecidableEq Tag]

theorem runTable_cast (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {q d q' d' : Nat} (hq : q=q') (hd : d=d')
    (program : Program Seed Tape Core Tag R q d) (seeds : List Seed) :
    runTable enc o challenge (cast hq hd program) seeds = runTable enc o challenge program seeds := by
  cases hq
  cases hd
  rfl

theorem runTable_pad (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {q d : Nat} (extraQ extraD : Nat)
    (program : Program Seed Tape Core Tag R q d) (seeds : List Seed) :
    runTable enc o challenge (pad extraQ extraD program) seeds = runTable enc o challenge program seeds := by
  induction program generalizing seeds with
  | done result => rfl
  | publicQuery req next ih =>
    simp only [pad,runTable_cast,runTable]
    exact ih (answer o req) (req.seed::seeds)
  | decryptQuery cipher next ih =>
    simp only [pad,runTable_cast,runTable]
    exact ih (tableOracle enc o challenge seeds cipher) seeds

theorem runReal_cast (enc : Seed → Tape → Core) (dec : Core → Option Seed) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {q d q' d' : Nat} (hq : q=q') (hd : d=d')
    (program : Program Seed Tape Core Tag R q d) (seeds : List Seed) :
    runReal enc dec o challenge (cast hq hd program) seeds = runReal enc dec o challenge program seeds := by
  cases hq
  cases hd
  rfl

theorem runReal_pad (enc : Seed → Tape → Core) (dec : Core → Option Seed) (o : Oracles Seed Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {q d : Nat} (extraQ extraD : Nat)
    (program : Program Seed Tape Core Tag R q d) (seeds : List Seed) :
    runReal enc dec o challenge (pad extraQ extraD program) seeds = runReal enc dec o challenge program seeds := by
  induction program generalizing seeds with
  | done result => rfl
  | publicQuery req next ih =>
    simp only [pad,runReal_cast,runReal]
    exact ih (answer o req) (req.seed::seeds)
  | decryptQuery cipher next ih =>
    simp only [pad,runReal_cast,runReal]
    exact ih (decryptionOracle enc dec o challenge cipher) seeds

end NuSeal.NativeCCA.InteractionBudget
