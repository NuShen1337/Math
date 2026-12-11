import Theoretical.Hierarchy.Toda.TodaQuantifierPrefixModel
import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel

namespace NPOracle.TodaExistential

/-- The auxiliary wires are deterministic. The check is imposed even for
subcomputations whose result is ignored by the enclosing selector. -/
structure Network (α β : Type) where
  check : UnboundedFormula (α ⊕ β)
  output : UnboundedFormula (α ⊕ β)

namespace Network

variable {α β γ δ : Type} {q w : Nat}

def Computes (C : Network α β) (x : α → Bool) (b : Bool) : Prop :=
  ∃ t : β → Bool, (∀ u, C.check.eval (Sum.elim x u) = true ↔ u = t) ∧
    C.output.eval (Sum.elim x t) = b

def Fits (C : Network α β) (b : Nat) : Prop := C.check.size ≤ b ∧ C.output.size ≤ b

def direct (p : UnboundedFormula α) : Network α Empty :=
  ⟨.literal true, p.renameInputs Sum.inl⟩

def place (f : β → γ) (p : UnboundedFormula (α ⊕ β)) : UnboundedFormula (α ⊕ γ) :=
  p.renameInputs (Sum.map id f)

def conjunction (A : Network α β) (B : Network α γ) : Network α (β ⊕ γ) :=
  ⟨.both (place Sum.inl A.check) (place Sum.inr B.check),
   .both (place Sum.inl A.output) (place Sum.inr B.output)⟩

abbrev StaticAux (q : Nat) (β γ : Type) := (Fin q × β) ⊕ γ

abbrev Wires (α : Type) (n : Nat) := Fin n → α

def answers (wire : Wires α (StaticParity.arity q w)) : Wires α q :=
  fun i => wire (StaticParity.positionEquiv q w (.inl i))

def control (wire : Wires α (StaticParity.arity q w)) (i : Fin q) : α :=
  wire (StaticParity.positionEquiv q w (.inr ⟨i, none⟩))

def block (wire : Wires α (StaticParity.arity q w)) (i : Fin q) : Wires α w :=
  fun j => wire (StaticParity.positionEquiv q w (.inr ⟨i, some j⟩))

def slot (i : Fin q) (j : β) : StaticAux q β γ := .inl (i, j)

def selectBlock (wire : Wires α (StaticParity.arity q w)) (i : Fin q) (C : Network α β) :
    UnboundedFormula (α ⊕ StaticAux q β γ) :=
  .select (.input (.inl (control wire i))) (place (slot i) C.output)
    (.both (.neg (.input (.inl (answers wire i)))) (.all fun j => .neg (.input (.inl (block wire i j)))))

def staticRead (wire : Wires α (StaticParity.arity q w))
    (verify : Fin q → Wires α w → Network α β)
    (readout : Wires α q → Network α γ) : Network α (StaticAux q β γ) :=
  let C i := verify i (block wire i)
  let D := readout (answers wire)
  ⟨.both (place Sum.inr D.check) (.all fun i => place (slot i) (C i).check),
   .both (place Sum.inr D.output) (.all fun i => selectBlock wire i (C i))⟩

end Network
end NPOracle.TodaExistential
