import Statement.Foundations.LoopMachine.StackCost

/-! # A finite set of active registers and an unused segment -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type}

structure Frame (A : Type) where
  mass : A → ℕ
  top : ℕ
  bank : A → Store
  clear : ∀ a i, top ≤ i → bank a i = []

def Frame.assign (B : Frame A) (w : A → Bits) : A → Store :=
  fun a => put (B.bank a) B.top (w a)

def Frame.extend (B : Frame A) (w : A → Bits) : Frame A :=
  ⟨B.mass,B.top+1,B.assign w,by
    intro a i hi
    simp only [assign,put,ite_eq_right (show i ≠ B.top from by omega)]
    exact B.clear a i (by omega)⟩

def Frame.view {D : Type} (B : Frame A) (f : D → A) : Frame D :=
  ⟨fun x => B.mass (f x),B.top,fun x => B.bank (f x),fun x => B.clear (f x)⟩

def WordProgram (B : Frame A) (w : A → Bits) : Prop :=
  Small B.mass (fun x => (w x).length) ∧ Can B.mass B.bank (B.assign w)

def unary (n : ℕ) : Bits := List.replicate n true

def NumberProgram (B : Frame A) (f : A → ℕ) : Prop :=
  WordProgram B (fun x => unary (f x))

end BoundaryDomains.Bounded.Stack
