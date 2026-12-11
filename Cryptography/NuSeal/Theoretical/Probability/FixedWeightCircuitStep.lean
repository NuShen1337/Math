import Theoretical.Probability.FixedWeightCircuitTable

/-! Fixed-width rank and binary-weight registers. Each step performs an actual
public-table lookup, unsigned comparison, subtraction, and word selection. -/
set_option maxHeartbeats 4000000
namespace NuSeal.FixedWeightCircuit
open NandArithmetic

abbrev width (M : Nat) := M + 1
abbrev stateSize (M : Nat) := width M + (width M + 1)
abbrev State (M : Nat) := Fin (stateSize M) → Bool

def state {M : Nat} (r h : Fin (width M) → Bool) : State M := adderInputs r h true
def one (M : Nat) : Fin (stateSize M) := carrySlot (width M)
def rankWord (M : Nat) : Circuit (stateSize M) (width M) := Circuit.select leftSlot
def weightWord (M : Nat) : Circuit (stateSize M) (width M) := Circuit.select rightSlot

@[simp] theorem state_one {M : Nat} (r h : Fin (width M) → Bool) : state r h (one M) = true := by
  simp [state, one]
@[simp] theorem rankWord_eval {M : Nat} (r h : Fin (width M) → Bool) :
    (rankWord M).eval (state r h) = r := by funext i; simp [rankWord, state]
@[simp] theorem weightWord_eval {M : Nat} (r h : Fin (width M) → Bool) :
    (weightWord M).eval (state r h) = h := by funext i; simp [weightWord, state]
@[simp] theorem rankWord_gates (M : Nat) : (rankWord M).gates = 0 := rfl
@[simp] theorem weightWord_gates (M : Nat) : (weightWord M).gates = 0 := rfl

/-- The dynamically selected binomial threshold. -/
def threshold (M k : Nat) : Circuit (stateSize M) (width M) :=
  lookup (one M) (weightWord M) (Nat.choose k) (M+1)

def lookupBudget (M : Nat) := 1 + (M+1) * (48 * (M+1) + 5)
@[simp] theorem threshold_gates (M k : Nat) : (threshold M k).gates = lookupBudget M := by
  simp [threshold, lookupBudget]

theorem threshold_value (M k : Nat) (hk : k ≤ M) (r h : Fin (width M) → Bool)
    (hh : wordValue h ≤ M) :
    wordValue ((threshold M k).eval (state r h)) = k.choose (wordValue h) := by
  simpa only [threshold, weightWord_eval] using
    lookup_value (one M) (weightWord M) (Nat.choose k) (M+1) (state r h)
      (state_one r h) (Nat.lt_two_pow_self.le) (by rw [weightWord_eval]; omega)
      (fun j _ => choose_fits M k j hk)

/-- The original one branch: h is nonzero and rank is at least choose(k,h). -/
def branch (M k : Nat) : Circuit (stateSize M) 1 :=
  (((Circuit.checkEQ (one M) (weightWord M) (Circuit.constWord (one M) (width M) 0)).comp
    Circuit.not).fanout
      (Circuit.checkLE (one M) (threshold M k) (rankWord M))).comp Circuit.and

def takeOne (k h r : Nat) : Bool := decide (h ≠ 0 ∧ k.choose h ≤ r)

@[simp] theorem branch_gates (M k : Nat) :
    (branch M k).gates = lookupBudget M + 60 * (M+1) + 7 := by
  simp [branch, width]
  omega

theorem branch_eval (M k : Nat) (hk : k ≤ M) (r h : Fin (width M) → Bool)
    (hh : wordValue h ≤ M) :
    (branch M k).eval (state r h) 0 = takeOne k (wordValue h) (wordValue r) := by
  have he := Circuit.eval_checkEQ (one M) (weightWord M)
    (Circuit.constWord (one M) (width M) 0) (state r h) (state_one r h)
  rw [weightWord_eval, Circuit.constWord_value _ _ _ _ (state_one r h) (by positivity)] at he
  have hl := Circuit.eval_checkLE (one M) (threshold M k) (rankWord M)
    (state r h) (state_one r h)
  rw [threshold_value M k hk r h hh, rankWord_eval] at hl
  rw [branch, Circuit.eval_andPair]
  simp only [Circuit.eval_comp, Circuit.eval_not]
  apply Bool.eq_iff_iff.mpr
  simp only [takeOne, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  simp only [Bool.eq_false_iff, ne_eq, he, hl]

def nextRank (M k : Nat) : Circuit (stateSize M) (width M) :=
  Circuit.muxWords (branch M k)
    (Circuit.subWords (one M) (rankWord M) (threshold M k)) (rankWord M)
def nextWeight (M k : Nat) : Circuit (stateSize M) (width M) :=
  Circuit.muxWords (branch M k)
    (Circuit.subWords (one M) (weightWord M) (Circuit.constWord (one M) (width M) 1))
    (weightWord M)

@[simp] theorem nextRank_gates (M k : Nat) :
    (nextRank M k).gates = 2 * lookupBudget M + 88 * (M+1) + 7 := by
  simp [nextRank, width]; omega
@[simp] theorem nextWeight_gates (M k : Nat) :
    (nextWeight M k).gates = lookupBudget M + 88 * (M+1) + 8 := by
  simp [nextWeight, width]; omega

theorem nextRank_value (M k : Nat) (hk : k ≤ M) (r h : Fin (width M) → Bool)
    (hh : wordValue h ≤ M) :
    wordValue ((nextRank M k).eval (state r h)) =
      if takeOne k (wordValue h) (wordValue r) then
        wordValue r - k.choose (wordValue h) else wordValue r := by
  simp only [nextRank, Circuit.eval_muxWords, branch_eval M k hk r h hh]
  split
  · rename_i hb
    have hle : k.choose (wordValue h) ≤ wordValue r := (of_decide_eq_true hb).2
    rw [Circuit.subWords_value _ _ _ _ (state_one r h), rankWord_eval,
      threshold_value M k hk r h hh]
    simpa only [rankWord_eval, threshold_value M k hk r h hh] using hle
  · rw [rankWord_eval]

theorem nextWeight_value (M k : Nat) (hk : k ≤ M) (r h : Fin (width M) → Bool)
    (hh : wordValue h ≤ M) :
    wordValue ((nextWeight M k).eval (state r h)) =
      if takeOne k (wordValue h) (wordValue r) then wordValue h - 1 else wordValue h := by
  have hc : wordValue ((Circuit.constWord (one M) (width M) 1).eval (state r h)) = 1 :=
    Circuit.constWord_value _ _ _ _ (state_one r h) (by simp [width])
  simp only [nextWeight, Circuit.eval_muxWords, branch_eval M k hk r h hh]
  split
  · rename_i hb
    have hn : wordValue h ≠ 0 := (of_decide_eq_true hb).1
    rw [Circuit.subWords_value _ _ _ _ (state_one r h), weightWord_eval, hc]
    rw [weightWord_eval, hc]
    omega
  · rw [weightWord_eval]

/-- One branch bit followed by the updated rank/weight/one registers. -/
def step (M k : Nat) : Circuit (stateSize M) (1 + stateSize M) :=
  (branch M k).fanout ((nextRank M k).fanout ((nextWeight M k).fanout
    (Circuit.select (fun _ : Fin 1 => one M))))

def stepBudget (M : Nat) := 4 * lookupBudget M + 236 * (M+1) + 22
@[simp] theorem step_gates (M k : Nat) : (step M k).gates = stepBudget M := by
  simp [step, stepBudget]; omega

theorem step_eval (M k : Nat) (hk : k ≤ M) (r h : Fin (width M) → Bool)
    (hh : wordValue h ≤ M) :
    (step M k).eval (state r h) =
      Fin.append (fun _ : Fin 1 => takeOne k (wordValue h) (wordValue r))
        (state ((nextRank M k).eval (state r h)) ((nextWeight M k).eval (state r h))) := by
  simp only [step, Circuit.eval_fanout]
  apply congrArg₂ Fin.append
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact branch_eval M k hk r h hh
  · simp only [state, adderInputs, Circuit.eval_select]
    apply congrArg (Fin.append ((nextRank M k).eval (state r h)))
    apply congrArg (Fin.append ((nextWeight M k).eval (state r h)))
    funext i
    exact state_one r h

end NuSeal.FixedWeightCircuit
