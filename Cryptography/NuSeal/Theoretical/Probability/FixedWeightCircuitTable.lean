import Theoretical.Probability.ModuloSamplerTM2
import MathlibImports

/-! A polynomial-size public-table lookup. Only public weight indices are
scanned; ranks and random tapes are never enumerated. -/
set_option maxHeartbeats 4000000
namespace NuSeal.FixedWeightCircuit
open NandArithmetic

/-- Lookup entries 0 through H-1 by binary equality and a shared mux chain. -/
def lookup {n w : Nat} (one : Fin n) (index : Circuit n w) (f : Nat → Nat) :
    Nat → Circuit n w
  | 0 => Circuit.constWord one w 0
  | H + 1 => Circuit.muxWords
      (Circuit.checkEQ one index (Circuit.constWord one w H))
      (Circuit.constWord one w (f H)) (lookup one index f H)

@[simp] theorem lookup_gates {n w : Nat} (one : Fin n) (index : Circuit n w)
    (f : Nat → Nat) (H : Nat) :
    (lookup one index f H).gates = 1 + H * (2 * index.gates + 48 * w + 5) := by
  induction H with
  | zero => simp [lookup]
  | succ H ih => simp [lookup, ih]; ring

/-- Correct on every binary index in the compiled public table. -/
theorem lookup_value {n w : Nat} (one : Fin n) (index : Circuit n w)
    (f : Nat → Nat) (H : Nat) (x : Fin n → Bool) (hone : x one = true)
    (hH : H ≤ 2 ^ w) (hi : wordValue (index.eval x) < H)
    (hf : ∀ j < H, f j < 2 ^ w) :
    wordValue ((lookup one index f H).eval x) = f (wordValue (index.eval x)) := by
  induction H with
  | zero => omega
  | succ H ih =>
    have hc : wordValue ((Circuit.constWord one w H).eval x) = H :=
      Circuit.constWord_value one w H x hone (by omega)
    have he := Circuit.eval_checkEQ one index (Circuit.constWord one w H) x hone
    rw [hc] at he
    simp only [lookup, Circuit.eval_muxWords]
    by_cases h : wordValue (index.eval x) = H
    · rw [ite_eq_left (he.mpr h), Circuit.constWord_value one w (f H) x hone (hf H (by omega)), h]
    · have hs : (Circuit.checkEQ one index (Circuit.constWord one w H)).eval x 0 = false :=
        Bool.eq_false_iff.mpr (fun hh => h (he.mp hh))
      rw [hs]
      exact ih (by omega) (by omega) (fun j hj => hf j (by omega))

/-- Every binomial table entry fits in a linear-width word, including k=0. -/
theorem choose_fits (M k j : Nat) (hk : k ≤ M) : k.choose j < 2 ^ (M + 1) := by
  have hs : k.choose j ≤ 2 ^ k := Nat.choose_le_two_pow k j
  exact lt_of_le_of_lt hs (Nat.pow_lt_pow_right (by decide) (by omega))

end NuSeal.FixedWeightCircuit
