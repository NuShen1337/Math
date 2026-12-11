import Theoretical.Hierarchy.Toda.TodaEmitModel
import Theoretical.Hierarchy.Toda.TodaWordModel

namespace NPOracle.TodaExistential.Emit

open BitEmit Quantifiers

/-- The number and polarities of the blocks are fixed, but the block
lengths may be arbitrary uniformly computed unary numbers. -/
inductive Shape {A : Type} (s : A → List Bool) : (A → Quantifiers) → Prop
  | done : Shape s (fun _ => .done)
  | ex {n : A → Nat} {q : A → Quantifiers} (hn : Counts s n) (h : Shape s q) :
      Shape s (fun a => .existsBits (n a) (q a))
  | all {n : A → Nat} {q : A → Quantifiers} (hn : Counts s n) (h : Shape s q) :
      Shape s (fun a => .forallBits (n a) (q a))

def MapIndex {A : Type} (s : A → List Bool) (g : A → Nat → Nat) : Prop :=
  ∀ ⦃B : Type⦄ ⦃t : B → List Bool⦄ (u : B → A), Writes t (fun v => s (u v)) →
    ∀ i : B → Nat, Counts t i → Counts t (fun v => g (u v) (i v))

def Routes {A : Type} {X I : A → Type} (s : A → List Bool)
    (addr : (a : A) → X a → Nat) (b : (a : A) → Numbering (I a)) (f : (a : A) → I a → X a) :=
  ∃ g, MapIndex s g ∧ ∀ a i, g a ((b a).index i).val = addr a (f a i)

def Leaf {A : Type} {X : A → Type} (s : A → List Bool)
    (addr : (a : A) → X a → Nat) (q : A → Quantifiers)
    (p : (a : A) → (Inputs (q a) → X a) → UnboundedFormula (X a)) : Prop :=
  ∀ ⦃B : Type⦄ ⦃t : B → List Bool⦄ (u : B → A), Writes t (fun v => s (u v)) →
    ∀ f : (v : B) → Inputs (q (u v)) → X (u v),
      Routes t (fun v => addr (u v)) (fun v => Word.order (q (u v))) f →
      Formula t (fun v => addr (u v)) (fun v => p (u v) (f v))

end NPOracle.TodaExistential.Emit
