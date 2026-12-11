import Theoretical.Machines.BitOracle.BitWriterModel
import Theoretical.Machines.Core.TM2ClockCircuitModel

namespace NPOracle.BitEmit

open BoundedTM2 ThresholdEncoding

def shiftCode {n : Nat} (base : Nat) (f : UnboundedFormula (Fin n)) :=
  encodeFormula (f.renameInputs (fun i => i.natAdd base))

variable {A K Λ σ : Type} {Γ : K → Type} {n cap : A → Nat}

def Form (s : A → List Bool) (base : A → Nat)
    (f : (a : A) → UnboundedFormula (Fin (n a))) :=
  Writes s (fun a => shiftCode (base a) (f a))

def Registers (s : A → List Bool) (base : A → Nat)
    (r : (a : A) → σ → UnboundedFormula (Fin (n a))) :=
  ∀ v, Form s base (fun a => r a v)

def Cells (s : A → List Bool) (base : A → Nat)
    (c : (a : A) → StackFormula Γ (cap a) (Fin (n a))) :=
  ∀ k (i : (a : A) → Fin (cap a)), Counts s (fun a => (i a).val) →
    ∀ v, Form s base (fun a => c a k (i a) v)

structure StateWriter (s : A → List Bool) (base : A → Nat)
    (f : (a : A) → ConfigurationFormula Γ Λ σ (cap a) (Fin (n a))) : Prop where
  label : Registers s base (fun a => (f a).label)
  register : Registers s base (fun a => (f a).register)
  cells : Cells s base (fun a => (f a).cells)

end NPOracle.BitEmit
