import Theoretical.Machines.Core.ClockedTM2MachineModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.ClockedTM2Budget.Input

open Turing

variable {K Λ σ Choice : Type}

inductive FrontSlot
  | raw
  | width
  | reversed
  deriving DecidableEq

instance : Fintype FrontSlot := Fintype.ofList [.raw, .width, .reversed]
  (by intro slot; cases slot <;> simp)

abbrev Slot (K : Type) := FrontSlot ⊕ Machine.Slot K

abbrev Alphabet (Γ : K → Type) : Slot K → Type
  | .inl _ => Bool
  | .inr slot => Machine.Alphabet Γ slot

instance {Γ : K → Type} [∀ k, Fintype (Γ k)] (slot : Slot K) : Fintype (Alphabet Γ slot) :=
  match slot with
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr (.base k) => inferInstanceAs (Fintype (Γ k))
  | .inr .fuel | .inr .scratch => inferInstanceAs (Fintype Bool)

inductive Label (Λ : Type)
  | seed | exponent | width | collect | clear | restore
  | run (phase : Machine.Label Λ)
  | done
  deriving DecidableEq

instance [Fintype Λ] : Fintype (Label Λ) :=
  Fintype.ofEquiv (Option (Fin 6 ⊕ Machine.Label Λ)) {
    toFun := fun
      | none => .done
      | some (.inr l) => .run l
      | some (.inl i) => ![.seed, .exponent, .width, .collect, .clear, .restore] i
    invFun := fun
      | .done => none
      | .run l => some (.inr l)
      | .seed => some (.inl 0)
      | .exponent => some (.inl 1)
      | .width => some (.inl 2)
      | .collect => some (.inl 3)
      | .clear => some (.inl 4)
      | .restore => some (.inl 5)
    left_inv := by
      rintro (_ | (i | _)) <;> try rfl
      fin_cases i <;> rfl
    right_inv := by intro label; cases label <;> rfl }

variable {Γ : K → Type}

abbrev Code := TM2.Stmt (Alphabet Γ) (Label Λ) (Machine.Register σ)
abbrev Cfg := TM2.Cfg (Alphabet Γ) (Label Λ) (Machine.Register σ)

def stage :
    StackPhaseLink.Phase (Machine.Alphabet Γ) (Machine.Label Λ) (Machine.Register σ)
      (Alphabet Γ) (Label Λ) (Machine.Register σ) where
  slot := .inr
  alphabet _ := rfl
  load := id
  save := id
  label := .run
  stop := .done

def set (label : Label Λ) : Code (Γ := Γ) (Λ := Λ) (σ := σ) :=
  .load (fun r => { r with digit := none }) (.goto fun _ => label)

def pop (slot : Slot K) (read : Alphabet Γ slot → Bool) (tail : Code (Γ := Γ) (Λ := Λ) (σ := σ)) :
    Code (Γ := Γ) (Λ := Λ) (σ := σ) :=
  .pop slot (fun r bit => { r with digit := bit.map read }) tail

def invalid : Code (Γ := Γ) (Λ := Λ) (σ := σ) :=
  .load (fun r => { r with digit := none, rejected := true }) .halt

/-- Read the clock exponent and payload length as unary fields. The
countdown is initialized as a one above the specified number of zeroes.
Only the length-delimited data field is given to the original machine. -/
def instructions (program : Choice → Λ → TM2.Stmt Γ Λ σ) (input : K) (letter : Bool → Γ input)
    (main : Λ) (choice : Option Choice) : Label Λ → Code (Γ := Γ) (Λ := Λ) (σ := σ)
  | .seed => .push (.inr .fuel) (fun _ => true) (set .exponent)
  | .exponent => pop (.inl .raw) id
      (.branch (·.digit == some true) (.push (.inr .fuel) (fun _ => false) (set .exponent))
        (.branch (·.digit.isSome) (set .width) invalid))
  | .width => pop (.inl .raw) id
      (.branch (·.digit == some true) (.push (.inl .width) (fun _ => true) (set .width))
        (.branch (·.digit.isSome) (set .collect) invalid))
  | .collect => pop (.inl .width) id
      (.branch (·.digit.isSome)
        (pop (.inl .raw) id (.branch (·.digit.isSome)
          (.push (.inl .reversed) (fun r => r.digit.getD false) (set .collect)) invalid))
        (set .clear))
  | .clear => pop (.inl .raw) id (.branch (·.digit.isSome) (set .clear) (set .restore))
  | .restore => pop (.inl .reversed) id (.branch (·.digit.isSome)
      (.push (.inr (.base input)) (fun r => letter (r.digit.getD false)) (set .restore))
      (set (.run (.borrow main))))
  | .run label => StackPhaseLink.code stage (Machine.instructions program choice label)
  | .done => .halt

variable [DecidableEq K]

def step (program : Choice → Λ → TM2.Stmt Γ Λ σ) (input : K) (letter : Bool → Γ input)
    (main : Λ) (choice : Option Choice) : Cfg (Γ := Γ) (Λ := Λ) (σ := σ) → Option (Cfg (Γ := Γ) (Λ := Λ) (σ := σ)) :=
  TM2.step (instructions program input letter main choice)

structure FrontTapes where
  raw : List Bool := []
  width : List Bool := []
  reversed : List Bool := []

def config (label : Label Λ) (r : σ) (front : FrontTapes) (base : Machine.Tapes Γ) (fuel : List Bool) :
    Cfg (Γ := Γ) (Λ := Λ) (σ := σ) :=
  ⟨some label, ⟨r, none, false⟩, fun
    | .inl .raw => front.raw
    | .inl .width => front.width
    | .inl .reversed => front.reversed
    | .inr k => Machine.tapes base fuel [] k⟩

def inputFrame (exponent : Nat) (data suffix : List Bool) : List Bool :=
  ThresholdEncoding.unary exponent ++ ThresholdEncoding.unary data.length ++ data ++ suffix

def fuelWord (exponent : Nat) : List Bool := List.replicate exponent false ++ [true]

def baseStart (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ)
    (data : List Bool) : TM2.Cfg Γ Λ σ :=
  ⟨some main, r, Function.update (fun _ => []) input (data.map letter)⟩

end NPOracle.ClockedTM2Budget.Input
