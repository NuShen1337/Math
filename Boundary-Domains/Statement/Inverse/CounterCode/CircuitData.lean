import Statement.Inverse.CounterCode.Commands

/-! # Finite control blocks with a distinguished exit -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {Q V : Type}

structure Instruction (Q : Type) where
  addr : ℕ
  motion : Motion
  label : Mark
  next : Bool → Q

def Instruction.relabel (i : Instruction Q) (f : Q → V) : Instruction V :=
  ⟨i.addr,i.motion,i.label,fun b => f (i.next b)⟩

def Instruction.dest (i : Instruction Q) (s : File) := i.next (bit (s i.addr))

def Instruction.act (i : Instruction Q) (s : File) := modifyAt s i.addr i.motion

abbrev Net (Q : Type) := Q → Option (Instruction Q)

structure Block where
  PC : Type
  finite : Fintype PC
  entry : PC
  code : PC → Instruction (Option PC)

attribute [instance] Block.finite

def Block.net (b : Block) : Net (Option b.PC) := Option.map b.code

def plain (a : Action) : Mark := ⟨false,false,a⟩

def single (i : ℕ) (m : Motion) (a : Action) : Block :=
  ⟨Unit,inferInstance,(),fun _ => ⟨i,m,plain a,fun _ => none⟩⟩

def front (b d : Block) : Option b.PC → Option (b.PC ⊕ d.PC)
  | none => some (.inr d.entry)
  | some x => some (.inl x)

def serial (b d : Block) : Block :=
  ⟨b.PC ⊕ d.PC,inferInstance,.inl b.entry,
    Sum.elim (fun x => (b.code x).relabel (front b d))
      (fun x => (d.code x).relabel (Option.map Sum.inr))⟩

def repeatBlock (i : ℕ) (b : Block) : Block :=
  ⟨Option b.PC,inferInstance,none,
    fun x => match x with
    | none => ⟨i,.keep,plain .pause,fun bit => if bit then none else some (some b.entry)⟩
    | some y => (b.code y).relabel some⟩

def block : Cmd → Block
  | .act i m x => single i m x
  | .seq p q => serial (block p) (block q)
  | .loop i p => repeatBlock i (block p)

def firstMark : Mark := ⟨true,false,.pause⟩
def lastMark : Mark := ⟨false,true,.pause⟩

def close (b : Block) : Option (Option b.PC) → Instruction (Option (Option b.PC))
  | none => ⟨0,.keep,firstMark,fun _ => some (some b.entry)⟩
  | some none => ⟨0,.keep,lastMark,fun _ => none⟩
  | some (some x) => (b.code x).relabel some

end BoundaryDomains.Counter
