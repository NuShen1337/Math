import Theoretical.Source.SourceProgramSerializationRecordBits
import Theoretical.Source.SourceProgramSerializationTemplate

/-! # Ordinary-bit wiring for template record assembly -/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand

namespace GeneratorWiring

/-- Every finite syntax record has at least its zero-size coordinate. -/
def recordSeed (n k cap : Nat) : Fin (recordLength n k cap) :=
  recordSizeSlot n k cap 0

def unaryVars (n k cap : Nat) :
    RecordExpr (recordLength n k cap + 2) n k cap :=
  RecordExpr.vars _ n k cap (fun i => i.castAdd 2)

def leftVars (n k cap right : Nat) :
    RecordExpr ((recordLength n k cap + right) + 2) n k cap :=
  RecordExpr.vars _ n k cap (fun i => (i.castAdd right).castAdd 2)

def rightVars (left n k cap : Nat) :
    RecordExpr ((left + recordLength n k cap) + 2) n k cap :=
  RecordExpr.vars _ n k cap (fun i => (i.natAdd left).castAdd 2)

def yesVars (n k a b : Nat) :
    RecordExpr ((1 + (recordLength n k a + recordLength n k b)) + 2) n k a :=
  RecordExpr.vars _ n k a (fun i => ((i.castAdd (recordLength n k b)).natAdd 1).castAdd 2)

def noVars (n k a b : Nat) :
    RecordExpr ((1 + (recordLength n k a + recordLength n k b)) + 2) n k b :=
  RecordExpr.vars _ n k b (fun i => ((i.natAdd (recordLength n k a)).natAdd 1).castAdd 2)

def condition (n k a b : Nat) :
    Expr ((1 + (recordLength n k a + recordLength n k b)) + 2) :=
  .var (((0 : Fin 1).castAdd (recordLength n k a + recordLength n k b)).castAdd 2)

@[simp] theorem vars_pinned_eval {input n k cap : Nat}
    (slots : Fin (recordLength n k cap) → Fin input) (x : Fin input → Bool) :
    (RecordExpr.vars (input+2) n k cap (fun i => (slots i).castAdd 2)).eval
      (KESelectorCircuit.pinned x) = SyntaxRecord.ofBits n k cap (x ∘ slots) := by
  rw [RecordExpr.eval_vars]
  congr 1
  funext i
  exact KESelectorCircuit.pinned_left x (slots i)

@[simp] theorem unaryVars_eval {n k cap : Nat} (p : SyntaxRecord n k cap) :
    (unaryVars n k cap).eval (KESelectorCircuit.pinned p.bits) = p := by
  simp [unaryVars, Function.comp_def]

@[simp] theorem leftVars_eval {n k cap right : Nat}
    (p : SyntaxRecord n k cap) (q : Fin right → Bool) :
    (leftVars n k cap right).eval (KESelectorCircuit.pinned (Fin.append p.bits q)) = p := by
  simp [leftVars, Function.comp_def]

@[simp] theorem rightVars_eval {left n k cap : Nat}
    (p : Fin left → Bool) (q : SyntaxRecord n k cap) :
    (rightVars left n k cap).eval (KESelectorCircuit.pinned (Fin.append p q.bits)) = q := by
  simp [rightVars, Function.comp_def]

@[simp] theorem yesVars_eval {n k a b : Nat} (bit : Fin 1 → Bool)
    (p : SyntaxRecord n k a) (q : SyntaxRecord n k b) :
    (yesVars n k a b).eval
      (KESelectorCircuit.pinned (Fin.append bit (Fin.append p.bits q.bits))) = p := by
  simp [yesVars, Function.comp_def]

@[simp] theorem noVars_eval {n k a b : Nat} (bit : Fin 1 → Bool)
    (p : SyntaxRecord n k a) (q : SyntaxRecord n k b) :
    (noVars n k a b).eval
      (KESelectorCircuit.pinned (Fin.append bit (Fin.append p.bits q.bits))) = q := by
  simp [noVars, Function.comp_def]

@[simp] theorem condition_eval {n k a b : Nat} (bit : Fin 1 → Bool)
    (p : SyntaxRecord n k a) (q : SyntaxRecord n k b) :
    (condition n k a b).eval
      (KESelectorCircuit.pinned (Fin.append bit (Fin.append p.bits q.bits))) = bit 0 := by
  simp [condition, Expr.eval]

@[simp] theorem unaryVars_bounded (n k cap : Nat) : (unaryVars n k cap).Bounded 0 :=
  RecordExpr.vars_bounded _ _ _ _ _
@[simp] theorem leftVars_bounded (n k cap right : Nat) : (leftVars n k cap right).Bounded 0 :=
  RecordExpr.vars_bounded _ _ _ _ _
@[simp] theorem rightVars_bounded (left n k cap : Nat) : (rightVars left n k cap).Bounded 0 :=
  RecordExpr.vars_bounded _ _ _ _ _
@[simp] theorem yesVars_bounded (n k a b : Nat) : (yesVars n k a b).Bounded 0 :=
  RecordExpr.vars_bounded _ _ _ _ _
@[simp] theorem noVars_bounded (n k a b : Nat) : (noVars n k a b).Bounded 0 :=
  RecordExpr.vars_bounded _ _ _ _ _
@[simp] theorem condition_cost (n k a b : Nat) : (condition n k a b).cost = 0 := rfl

end GeneratorWiring
end NuSeal.SourceProgramSerialization
