import Theoretical.Hierarchy.Advice.ParityIsolationModel
import Theoretical.Witness.WitnessProbability
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace NPOracle.ParityIsolation

private theorem row_add {n : Nat} (r s : Row n) (x : Vector n) :
    rowValue (r + s) x = rowValue r x + rowValue s x := by
  simp only [rowValue, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ac_rfl

private theorem row_zero_left {n : Nat} (x : Vector n) : rowValue 0 x = 0 := by
  simp [rowValue]

private theorem row_zero_coeffs {n : Nat} (x : Vector n) (b : ZMod 2) : rowValue (0, b) x = b := by
  simp [rowValue]

private theorem row_single {n : Nat} (x : Vector n) (i : Fin n) (a b : ZMod 2) :
    rowValue (Pi.single i a, b) x = a * x i + b := by
  unfold rowValue
  congr 1
  change (∑ j, (Pi.single i a : Vector n) j * x j) = a * x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · simp

private theorem row_pair_surjective {n : Nat} {x y : Vector n} (hxy : x ≠ y) :
    Function.Surjective (fun r : Row n => (rowValue r x, rowValue r y)) := by
  classical
  have hw : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hw
  rintro ⟨u, v⟩
  let a := (v - u) / (y i - x i)
  let b := u - a * x i
  have hd : y i - x i ≠ 0 := sub_ne_zero.mpr hi.symm
  have hav : a * (y i - x i) = v - u := div_mul_cancel₀ _ hd
  refine ⟨(Pi.single i a, b), Prod.ext ?_ ?_⟩
  · change rowValue (Pi.single i a, b) x = u
    rw [row_single]
    simp only [b]
    ring
  · change rowValue (Pi.single i a, b) y = v
    rw [row_single]
    calc
      a * y i + b = a * (y i - x i) + u := by dsimp only [b]; ring
      _ = v := by rw [hav]; ring

private def evaluation {n k : Nat} (x : Vector n) : Tape n k →+ Vector k where
  toFun tape := hashValue tape x
  map_zero' := funext fun _ => row_zero_left x
  map_add' a b := funext fun j => row_add (a j) (b j) x

private def pairEvaluation {n k : Nat} (x y : Vector n) : Tape n k →+ Vector k × Vector k where
  toFun tape := (hashValue tape x, hashValue tape y)
  map_zero' := Prod.ext (evaluation x).map_zero (evaluation y).map_zero
  map_add' a b := Prod.ext ((evaluation x).map_add a b) ((evaluation y).map_add a b)

private theorem event_count_kernel {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) :
    eventCount A (fun a => f a = 0) * Fintype.card B = Fintype.card A := by
  rw [eventCount_card, ← Nat.card_eq_fintype_card (α := B), ← Nat.card_eq_fintype_card (α := A)]
  exact AddSubgroup.card_ker_mul_card_of_surjective hf

/-- Exactly one fraction `2^(-k)` of the affine hash tapes sends a given
point to the zero bucket. -/
theorem zero_bucket_fiber {n : Nat} (k : Nat) (x : Vector n) :
    eventCount (Tape n k) (fun tape => hashValue tape x = 0) * 2 ^ k = Fintype.card (Tape n k) := by
  have onto : Function.Surjective (evaluation (k := k) x) := by
    intro b
    refine ⟨fun j => (0, b j), ?_⟩
    funext j
    exact row_zero_coeffs x (b j)
  simpa only [evaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.card_fun, ZMod.card, Fintype.card_fin] using
    event_count_kernel (evaluation x) onto

/-- Distinct points hit the zero bucket with exactly the product of their
individual probabilities. Both components use the same hash tape. -/
theorem zero_bucket_pair_fiber {n : Nat} (k : Nat) {x y : Vector n} (hxy : x ≠ y) :
    eventCount (Tape n k) (fun tape => hashValue tape x = 0 ∧ hashValue tape y = 0) * (2 ^ k * 2 ^ k) =
      Fintype.card (Tape n k) := by
  classical
  have onto : Function.Surjective (pairEvaluation (k := k) x y) := by
    rintro ⟨u, v⟩
    choose rows h using fun j : Fin k => row_pair_surjective hxy (u j, v j)
    refine ⟨rows, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
    · exact congrArg Prod.fst (h j)
    · exact congrArg Prod.snd (h j)
  simpa only [pairEvaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.zero_eq_mk, Prod.mk.injEq,
    Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] using
      event_count_kernel (pairEvaluation x y) onto

end NPOracle.ParityIsolation
