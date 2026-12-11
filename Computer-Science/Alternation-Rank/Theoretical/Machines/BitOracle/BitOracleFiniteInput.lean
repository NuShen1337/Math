import Theoretical.Machines.BitOracle.BitOracleFiniteModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.BitOracleFinite

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat

noncomputable section

variable (M : Machine) (L : List Bool → Prop) (cut : Nat)

open BitMachineCompose

def bank (w : ∀ k, List (M.base.Γ k)) : Tapes M
  | none => []
  | some k => w k

def bits (s : List Bool) := bank M (initial M s).stk

def image (c : M.base.Cfg) : Cfg M :=
  ⟨some (c.l.elim (.inl true) .inr),(c.var,false),bank M c.stk⟩

private theorem cons (b : Bool) (s : List Bool) :
    Function.update (bits M s) (some M.base.k₀) (M.inputAlphabet.symm b :: (bits M s) (some M.base.k₀)) =
      bits M (b::s) := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases e : k = M.base.k₀
    · subst k; simp [bits,bank,initial,init_at]
    · simp [bits,bank,initial,Function.update,e,init_else _ _ e]

theorem pop_eq (b : Bool) (s : List Bool) :
    Function.update (bits M (b::s)) (some M.base.k₀) ((bits M (b::s) (some M.base.k₀)).tail) = bits M s := by
  rw [← cons,Function.update_self,List.tail_cons,Function.update_idem,Function.update_eq_self]

private theorem step_read (b : Bool) (s : List Bool) (r : Reg M) (y n : Code M) :
    TM2.stepAux (readBit M y n) r (bits M (b::s)) =
      TM2.stepAux (if b then y else n) (r.1,b) (bits M s) := by
  simp only [readBit,TM2.stepAux]
  erw [pop_eq M b s]
  cases b <;> simp [bits,bank,initial,init_at]

private theorem lookup_run (s rev tail : List Bool) (r : Reg M) :
    let c := TM2.stepAux (lookup M L s.length rev) r (bits M (s ++ tail))
    c.l = none ∧ c.stk none = [characteristic L (rev.reverse ++ s)] := by
  induction s generalizing rev r with
  | nil => simp [lookup,TM2.stepAux,bits,bank]
  | cons b s ih =>
    simp only [List.length_cons,List.cons_append,lookup,step_read]
    have run := ih (b::rev) (r.1,b)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at run
    cases b <;> exact run

private theorem restore (n : Nat) (s : List Bool) (r : Reg M) :
    TM2.stepAux (putBack M n) r (bits M s) = image M (initial M (List.replicate n true ++ s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [putBack,TM2.stepAux]
    erw [cons M true s]
    rw [ih, List.replicate_succ',List.append_assoc,List.singleton_append]

theorem past_cut (s : List Bool) (j : Nat) (r : Reg M) :
    TM2.stepAux (inspect M L cut j) r (bits M (List.replicate cut true ++ s)) =
      image M (initial M (List.replicate (j+cut) true ++ s)) := by
  induction cut generalizing j r with
  | zero => exact restore M j s r
  | succ cut ih =>
    simp only [inspect,List.replicate_succ,List.cons_append,step_read,↓reduceIte]
    rw [ih,show j+1+cut = j+(cut+1) by omega]

theorem below_cut (s tail : List Bool) (n j : Nat) (r : Reg M) (small : n < cut) (size : s.length = j+n) :
    let c := TM2.stepAux (inspect M L cut j) r (bits M (List.replicate n true ++ false :: (s ++ tail)))
    c.l = none ∧ c.stk none = [characteristic L s] := by
  induction cut generalizing n j r with
  | zero => omega
  | succ cut ih =>
    cases n with
    | zero =>
      simp only [Nat.add_zero] at size
      subst j
      simp only [inspect,List.replicate_zero,List.nil_append,step_read,Bool.false_eq_true,↓reduceIte]
      exact lookup_run M L s [] tail (r.1,false)
    | succ n =>
      simp only [inspect,List.replicate_succ,List.cons_append,step_read,↓reduceIte]
      exact ih n (j+1) (r.1,true) (by omega) (by omega)

theorem entry (O : List Bool → Bool) (s : List Bool) :
    (machine M L cut).step O (initial (machine M L cut) s) =
      some (TM2.stepAux (inspect M L cut 0) (M.base.initialState,false) (bits M s)) := by
  have eq : (initial (machine M L cut) s).stk = bits M s := by
    funext k
    change Stack M at k
    cases k with
    | none => rfl
    | some k =>
      by_cases h : k = M.base.k₀
      · subst k; simp [initial,initList,bits,bank,machine]; rfl
      · simp [initial,initList,bits,bank,machine,h]
  change some (TM2.stepAux (inspect M L cut 0) (M.base.initialState,false)
    (initial (machine M L cut) s).stk) = _
  rw [eq]

end

end NPOracle.BitOracleFinite
