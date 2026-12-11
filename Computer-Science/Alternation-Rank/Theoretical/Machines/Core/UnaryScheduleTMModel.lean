import Theoretical.Machines.Core.UnaryHornerTMModel

namespace NPOracle.UnaryScheduleTM

open Turing Polynomial

noncomputable section

variable {n : Nat} (P : Fin n → Polynomial Nat)

abbrev Stack (n : Nat) := Bool ⊕ (UnaryHornerTM.Slot ⊕ Fin n)
abbrev Alphabet {n : Nat} : Stack n → Type
  | .inr (.inr _) => Unit
  | _ => Bool

def coeffs (i : Fin n) := UnaryHornerTM.coefficientsOf (P i)
def active (i : Fin n) := UnaryHornerTM.finalSlot (coeffs P i).length false
abbrev Label := Bool ⊕ (Fin (n+1) ⊕ ((i : Fin n) × Option (UnaryHornerTM.Label (coeffs P i).length)))
abbrev Code := TM2.Stmt (Alphabet (n := n)) (Label P) (Option Bool)
abbrev Cfg := TM2.Cfg (Alphabet (n := n)) (Label P) (Option Bool)
abbrev Tapes (n : Nat) := ∀ k : Stack n, List (Alphabet k)

def phase (i : Fin n) : StackPhaseLink.Phase UnaryHornerTM.Alphabet
    (UnaryHornerTM.Label (coeffs P i).length) Bool (Alphabet (n := n)) (Label P) (Option Bool) where
  slot k := .inr (.inl k)
  alphabet _ := rfl
  label l := .inr (.inr ⟨i,some l⟩)
  stop := .inr (.inr ⟨i,none⟩)
  load r := r.getD false
  save := some

def jump (l : Label P) : Code P := .load (fun _ => none) (.goto fun _ => l)

/-- Count the word and restore it, then evaluate each polynomial on the
same unary base. Transfer each value to its own unit-alphabet counter. -/
def instructions : Label P → Code P
  | .inl false => .pop (.inl false) (fun _ b => b)
      (.branch Option.isSome
        (.push (.inl true) (fun r => r.getD false)
          (.push (.inr (.inl (.inl false))) (fun _ => true) (jump P (.inl false))))
        (jump P (.inl true)))
  | .inl true => .pop (.inl true) (fun _ b => b)
      (.branch Option.isSome (.push (.inl false) (fun r => r.getD false) (jump P (.inl true)))
        (jump P (.inr (.inl 0))))
  | .inr (.inl j) => if h : j.val < n then
      .load (fun _ => some false) (.goto fun _ => .inr (.inr ⟨⟨j.val,h⟩,some (.enter 0 false)⟩))
    else .halt
  | .inr (.inr ⟨i,some l⟩) => StackPhaseLink.code (phase P i) (UnaryHornerTM.instructions (coeffs P i) l)
  | .inr (.inr ⟨i,none⟩) => .pop (.inr (.inl (.inr (active P i)))) (fun _ b => b)
      (.branch Option.isSome (.push (.inr (.inr i)) (fun _ => ())
        (.load (fun _ => some false) (.goto fun _ => .inr (.inr ⟨i,none⟩))))
        (jump P (.inr (.inl i.succ))))

def machine : FinTM2 where
  K := Stack n
  Γ := Alphabet
  Λ := Label P
  σ := Option Bool
  k₀ := .inl false
  k₁ := .inl false
  main := .inl false
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions P

def bank (word rev : List Bool) (base : Nat) (flag : Bool) (value : Nat) (counts : Fin n → Nat) : Tapes n
  | .inl false => word
  | .inl true => rev
  | .inr (.inl (.inl false)) => UnaryProductTM.cells base
  | .inr (.inl (.inl true)) => []
  | .inr (.inl (.inr b)) => UnaryProductTM.cells (if b = flag then value else 0)
  | .inr (.inr i) => List.replicate (counts i) ()

def counts (width j : Nat) (i : Fin n) : Nat :=
  if i.val < j then (P i).eval width else 0

def stage (word : List Bool) (j : Fin (n+1)) : Cfg P :=
  ⟨some (.inr (.inl j)),none,bank word [] word.length false 0 (counts P word.length j.val)⟩

def final (word : List Bool) : Cfg P :=
  ⟨none,none,bank word [] word.length false 0 (fun i => (P i).eval word.length)⟩

def work : Nat → Polynomial Nat
  | 0 => C 2 * (X + C 1)
  | j+1 => work j + if h : j < n then
      C 1 + UnaryHornerTM.clockPolynomial (coeffs P ⟨j,h⟩) 0 + (P ⟨j,h⟩ + C 1) else 0

def timeBound := work P n + C 1

end

end NPOracle.UnaryScheduleTM
