import Theoretical.Machines.BitOracle.BitWriterModel
import Theoretical.Hierarchy.Toda.TodaPrefixQueryModel

namespace NPOracle.TodaExistential.Emit

open BitEmit ThresholdEncoding

/-- Natural addresses let nested network components share a single output
alphabet, independently of the local types used for their ports. -/
def code {X : Type} (addr : X → Nat) : UnboundedFormula X → List Bool
  | .literal b => [false,false,b]
  | .input x => [false,true,false] ++ unary (addr x)
  | .neg p => [false,true,true] ++ code addr p
  | @UnboundedFormula.all _ k f =>
    [true,false,false] ++ unary k ++ (List.finRange k).flatMap fun i => code addr (f i)
  | @UnboundedFormula.any _ k f =>
    [true,false,true] ++ unary k ++ (List.finRange k).flatMap fun i => code addr (f i)

def Formula {A : Type} {X : A → Type} (s : A → List Bool) (addr : (a : A) → X a → Nat)
    (f : (a : A) → UnboundedFormula (X a)) :=
  Writes s (fun a => code (addr a) (f a))

def locations {X Y : Type} (addr : X → Nat) (base : Nat) (ord : Numbering Y) : X ⊕ Y → Nat :=
  Sum.elim addr (fun j => base + (ord.index j).val)

structure Ready {A : Type} {X Y : A → Type} (s : A → List Bool) (addr : (a : A) → X a → Nat)
    (base : A → Nat) (ord : (a : A) → Numbering (Y a)) (C : (a : A) → Network (X a) (Y a)) : Prop where
  check : Formula s (fun a => locations (addr a) (base a) (ord a)) (fun a => (C a).check)
  output : Formula s (fun a => locations (addr a) (base a) (ord a)) (fun a => (C a).output)

end NPOracle.TodaExistential.Emit
