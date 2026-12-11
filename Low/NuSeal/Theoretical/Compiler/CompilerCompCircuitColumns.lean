import Theoretical.Compiler.CompilerCompCircuitArithmetic
import Theoretical.Compiler.CompilerSignedPayloadSelect

set_option backward.isDefEq.respectTransparency false

/-!
# Forward sorted/sign columns for Comp

Ext uses an original column's inverse position. Comp instead selects the
original column whose inverse rank equals the requested sorted position. This
circuit uses the proved strict tag/index ranks, including ties, and applies
the sign bit at that sorted position.
-/
namespace NuSeal.CompilerCompCircuit
open NandArithmetic CompilerMixing
open scoped BigOperators

/-- Select the candidate whose inverse rank equals the requested sorted position. -/
def forwardBit {m n : Nat} (one : Fin m) (ranks : Fin n → Circuit m n)
    (position : Fin n) (slots : Fin n → Fin m) : Circuit m 1 :=
  (Circuit.all one (fun j =>
    ((Circuit.checkEQ one (ranks j) (Circuit.constWord one n position.val)).fanout
      (Circuit.select (fun _ : Fin 1 => slots j))).comp Circuit.nand)).comp Circuit.not

theorem forwardBit_eval {m n : Nat} (one : Fin m) (ranks : Fin n → Circuit m n)
    (position : Fin n) (slots : Fin n → Fin m) (x : Fin m → Bool) (ho : x one = true)
    (pi : Equiv.Perm (Fin n)) (hr : ∀ j, wordValue ((ranks j).eval x) = (pi.symm j).val) :
    (forwardBit one ranks position slots).eval x 0 = x (slots (pi position)) := by
  classical
  have he (j : Fin n) :
      (Circuit.checkEQ one (ranks j) (Circuit.constWord one n position.val)).eval x 0 = true ↔
        j = pi position := by
    rw [Circuit.eval_checkEQ _ _ _ _ ho,
      Circuit.constWord_value _ _ _ _ ho (position.isLt.trans Nat.lt_two_pow_self), hr]
    constructor
    · intro h
      have hh : pi.symm j = position := Fin.ext h
      exact (pi.apply_symm_apply j).symm.trans (congrArg pi hh)
    · intro h
      subst j
      simp
  have hn (j : Fin n) :
      (((Circuit.checkEQ one (ranks j) (Circuit.constWord one n position.val)).fanout
        (Circuit.select (fun _ : Fin 1 => slots j))).comp Circuit.nand).eval x 0 = true ↔
          ¬ (j = pi position ∧ x (slots j) = true) := by
    rw [Circuit.eval_comp, Circuit.eval_nand, Circuit.eval_fanout, Circuit.eval_select]
    change (!( (Circuit.checkEQ one (ranks j) (Circuit.constWord one n position.val)).eval x 0 &&
      x (slots j))) = true ↔ _
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    simp only [ne_eq, Bool.and_eq_true, he]
  apply Bool.eq_iff_iff.mpr
  rw [forwardBit, Circuit.eval_comp, Circuit.eval_not, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [ne_eq, Circuit.eval_all _ _ _ ho, hn]
  constructor
  · intro h
    by_cases hx : x (slots (pi position)) = true
    · exact hx
    · exact False.elim (h (fun j hj => hx (hj.1 ▸ hj.2)))
  · intro hx h
    exact h (pi position) ⟨rfl, hx⟩

theorem forwardBit_gates_le {m n : Nat} (one : Fin m) (ranks : Fin n → Circuit m n)
    (position : Fin n) (slots : Fin n → Fin m) (g : Nat) (hg : ∀ j, (ranks j).gates ≤ g) :
    (forwardBit one ranks position slots).gates ≤ n*(2*g+40*n+7)+1 := by
  simp only [forwardBit, Circuit.gates_comp, Circuit.gates_all, Circuit.gates_fanout,
    Circuit.gates_checkEQ, Circuit.gates_constWord, Circuit.gates_select,
    Circuit.gates_nand, Circuit.gates_not]
  have hs : (∑ j : Fin n, (2*((ranks j).gates+1)+40*n+2+0+1)) ≤ n*(2*(g+1)+40*n+3) := by
    calc
      _ ≤ ∑ _j : Fin n, (2*(g+1)+40*n+3) := by
        apply Finset.sum_le_sum
        intro j _
        have h := hg j
        omega
      _ = _ := by simp
  nlinarith

/-- The forward permutation word, with every tag rank computed on actual input. -/
def forwardWord {m n t r : Nat} (seed one : Fin m)
    (tags : Fin n → Fin t → Fin m) (position : Fin n)
    (payload : Fin n → Fin r → Fin m) : Circuit m r :=
  Circuit.bundle (fun b => forwardBit one (fun j => CompilerTagCircuit.rankCircuit seed tags j)
    position (fun j => payload j b))

theorem forwardWord_eval {m n t r : Nat} (seed one : Fin m)
    (tags : Fin n → Fin t → Fin m) (position : Fin n)
    (payload : Fin n → Fin r → Fin m) (x : Fin m → Bool) (ho : x one = true) :
    (forwardWord seed one tags position payload).eval x =
      x ∘ payload ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))) position) := by
  funext b
  simp only [forwardWord, Circuit.eval_bundle, Function.comp_apply]
  exact forwardBit_eval one _ position _ x ho _ (fun j => CompilerTagCircuit.rankCircuit_inverse seed tags j x)

def forwardGateBound (n t r : Nat) : Nat :=
  r*(n*(2*CompilerTagCircuit.gateBound n t+40*n+7)+1)

theorem forwardWord_gates_le {m n t r : Nat} (seed one : Fin m)
    (tags : Fin n → Fin t → Fin m) (position : Fin n)
    (payload : Fin n → Fin r → Fin m) :
    (forwardWord seed one tags position payload).gates ≤ forwardGateBound n t r := by
  simp only [forwardWord, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _b : Fin r, (n*(2*CompilerTagCircuit.gateBound n t+40*n+7)+1) := by
      apply Finset.sum_le_sum
      intro b _
      exact forwardBit_gates_le one _ position _ _ (fun j => CompilerTagCircuit.rankCircuit_gates_le seed tags j)
    _ = _ := by simp [forwardGateBound]

/-- Negate a canonical residue with an actual subtraction and reduction DAG. -/
def negateResidue {m : Nat} (one : Fin m) (w q : Nat) (a : Circuit m (w+1)) :
    Circuit m (w+1) :=
  Circuit.modWord one (Circuit.subWords one (Circuit.constWord one (w+1) q) a) w q

theorem negateResidue_cast {m : Nat} (one : Fin m) (w q : Nat) (a : Circuit m (w+1))
    (x : Fin m → Bool) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w)
    (ha : wordValue (a.eval x) < q) :
    (wordValue ((negateResidue one w q a).eval x) : ZMod q) = -(wordValue (a.eval x) : ZMod q) := by
  have hqfit : q < 2^(w+1) := by
    have hp : 0 < 2^w := by positivity
    simp only [pow_succ]
    omega
  have hc := Circuit.constWord_value one (w+1) q x ho hqfit
  rw [negateResidue, Circuit.modWord_value _ _ _ _ _ ho hq hfit,
    Circuit.subWords_value _ _ _ _ ho (by rw [hc]; omega), hc, ZMod.natCast_mod,
    Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]

def signedResidue {m : Nat} (one : Fin m) (w q : Nat) (sign : Fin m)
    (a : Circuit m (w+1)) : Circuit m (w+1) :=
  Circuit.muxWords (Circuit.select (fun _ : Fin 1 => sign)) (negateResidue one w q a) a

theorem signedResidue_cast {m : Nat} (one : Fin m) (w q : Nat) (sign : Fin m)
    (a : Circuit m (w+1)) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) (ha : wordValue (a.eval x) < q) :
    (wordValue ((signedResidue one w q sign a).eval x) : ZMod q) =
      signAction (x sign) (wordValue (a.eval x) : ZMod q) := by
  simp only [signedResidue, Circuit.eval_muxWords, Circuit.eval_select, Function.comp_def, signAction]
  split_ifs
  · exact negateResidue_cast one w q a x ho hq hfit ha
  · rfl

/-- Sorted-position sign, applied after selecting its original matrix column. -/
def signedForwardWord {m n t : Nat} (seed one : Fin m) (w q : Nat)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m) (position : Fin n)
    (payload : Fin n → Fin (w+1) → Fin m) : Circuit m (w+1) :=
  signedResidue one w q (signs position) (forwardWord seed one tags position payload)

theorem signedForwardWord_cast {m n t : Nat} (seed one : Fin m) (w q : Nat)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m) (position : Fin n)
    (payload : Fin n → Fin (w+1) → Fin m) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w)
    (ha : ∀ j, wordValue (x ∘ payload j) < q) :
    (wordValue ((signedForwardWord seed one w q tags signs position payload).eval x) : ZMod q) =
      signAction (x (signs position))
        (wordValue (x ∘ payload ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))) position)) : ZMod q) := by
  rw [signedForwardWord, signedResidue_cast _ _ _ _ _ _ ho hq hfit]
  · rw [forwardWord_eval _ _ _ _ _ _ ho]
  · rw [forwardWord_eval _ _ _ _ _ _ ho]
    exact ha _

@[simp] theorem signedResidue_gates {m : Nat} (one : Fin m) (w q : Nat) (sign : Fin m)
    (a : Circuit m (w+1)) :
    (signedResidue one w q sign a).gates =
      2*a.gates + 2+28*(w+1)+(w+1)*(48*(w+1)+2) := by
  simp [signedResidue, negateResidue]
  omega

def signedForwardGateBound (n t w : Nat) : Nat :=
  2*forwardGateBound n t (w+1)+2+28*(w+1)+(w+1)*(48*(w+1)+2)

theorem signedForwardWord_gates_le {m n t : Nat} (seed one : Fin m) (w q : Nat)
    (tags : Fin n → Fin t → Fin m) (signs : Fin n → Fin m) (position : Fin n)
    (payload : Fin n → Fin (w+1) → Fin m) :
    (signedForwardWord seed one w q tags signs position payload).gates ≤ signedForwardGateBound n t w := by
  rw [signedForwardWord, signedResidue_gates]
  have h := forwardWord_gates_le seed one tags position payload
  unfold signedForwardGateBound
  omega

end NuSeal.CompilerCompCircuit
