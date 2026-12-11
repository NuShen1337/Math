import Theoretical.Compiler.CompilerCompCircuitBatch
import Theoretical.Compiler.CompilerExpansion

set_option backward.isDefEq.respectTransparency false

/-!
# Constant row-shear circuits act on the genuine quotient coefficients

The scalar in every original row step is a natural-number constant in Rq.
This file connects modular coefficient arithmetic with the actual quotient,
rather than replacing multiplication with an assumed coefficient interface.
-/
namespace NuSeal.CompilerCompCircuit
open NandArithmetic CompilerMixing RingEncoding

/-- Decode the word array as a row-by-payload matrix over the residue ring. -/
def decodeCells {rows payload w : Nat} (q : Nat)
    (a : Fin (rows*payload) → Fin (w+1) → Bool) : Matrix (Fin rows) (Fin payload) (ZMod q) :=
  fun i j => (wordValue (a (finProdFinEquiv (i,j))) : ZMod q)

theorem rowBatch_decode {m rows w : Nat} (payload : Nat) (target source : Fin rows)
    (scalar : Fin (w+1) → Fin m) (q : Nat) (hq : 0 < q) (hfit : q ≤ 2^w)
    (x : Fin m → Bool) (a : Fin (rows*payload) → Fin (w+1) → Bool) :
    decodeCells q (batchState q (rowBatch payload target source scalar) x a) =
      rowShear target source (wordValue (x ∘ scalar) : ZMod q) (decodeCells q a) := by
  funext i j
  simp only [decodeCells, rowBatch_value payload target source scalar q hq hfit]
  by_cases hi : i = target
  · subst i
    simp [rowShear, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, decodeCells]
  · simp [rowShear, hi, decodeCells]

/-- A fixed row address and raw scalar location, all chosen before input bits. -/
structure RowOp (m rows w : Nat) where
  target : Fin rows
  source : Fin rows
  scalar : Fin (w+1) → Fin m
  distinct : source ≠ target

/-- Interpreting syntax reads only the ordinary input scalar word. -/
def RowOp.step {m rows w : Nat} (R : Type*) [NatCast R]
    (u : RowOp m rows w) (x : Fin m → Bool) : RowShearStep R (Fin rows) where
  target := u.target
  source := u.source
  coeff := (wordValue (x ∘ u.scalar) : R)
  distinct := u.distinct

def rowBatches {m rows w : Nat} (payload : Nat) (us : List (RowOp m rows w)) :
    List (Batch m (rows*payload) w) :=
  us.map (fun u => rowBatch payload u.target u.source u.scalar)

@[simp] theorem rowBatches_length {m rows w : Nat} (payload : Nat) (us : List (RowOp m rows w)) :
    (rowBatches payload us).length = us.length := by simp [rowBatches]

/-- Complete sequential row mixing, including dependencies on earlier rows. -/
theorem rowBatches_decode {m rows w : Nat} (payload : Nat) (us : List (RowOp m rows w))
    (q : Nat) (hq : 0 < q) (hfit : q ≤ 2^w) (x : Fin m → Bool)
    (a : Fin (rows*payload) → Fin (w+1) → Bool) :
    decodeCells q (batchesState q x (rowBatches payload us) a) =
      applyRowShears (us.map (fun u => u.step (ZMod q) x)) (decodeCells q a) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih =>
    simp only [rowBatches, List.map_cons, batchesState, applyRowShears]
    rw [← rowBatches, ih, rowBatch_decode payload u.target u.source u.scalar q hq hfit]
    rfl

section Quotient
variable {q d : Nat} [Fact (1 < q)]

/-- Coefficients commute with multiplication by the actual constant scalar. -/
theorem coefficient_nat_mul (hd : 0 < d) (c : Nat) (a : Rq q d) (k : Fin d) :
    coeffEquiv hd ((c : Rq q d) * a) k = (c : ZMod q) * coeffEquiv hd a k := by
  simpa only [Int.cast_natCast] using CompilerExpansion.coefficient_int_mul hd (c : Int) a k

/-- Every output coefficient of one true quotient-ring row addition. -/
theorem rowShear_coefficient {I J : Type*} [DecidableEq I] (hd : 0 < d)
    (target source : I) (c : Nat) (A : Matrix I J (Rq q d)) (i : I) (j : J) (k : Fin d) :
    coeffEquiv hd ((rowShear target source (c : Rq q d) A) i j) k =
      rowShear target source (c : ZMod q) (fun i j => coeffEquiv hd (A i j) k) i j := by
  by_cases hi : i = target
  · subst i
    simp only [rowShear, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, Pi.add_apply, coefficient_nat_mul]
  · simp [rowShear, hi]

/-- The same coefficient bridge for targets, with no matrix-column argument. -/
theorem rowShear_target_coefficient {I : Type*} [DecidableEq I] (hd : 0 < d)
    (target source : I) (c : Nat) (v : I → Rq q d) (i : I) (k : Fin d) :
    coeffEquiv hd ((rowShear target source (c : Rq q d) v) i) k =
      rowShear target source (c : ZMod q) (fun i => coeffEquiv hd (v i) k) i := by
  by_cases hi : i = target
  · subst i
    simp only [rowShear, ite_true, smul_eq_mul, map_add, Pi.add_apply, coefficient_nat_mul]
  · simp [rowShear, hi]

/-- Row mixing in the quotient equals row mixing over every real basis coordinate. -/
theorem applyRowShears_coefficient {m rows w : Nat} {J : Type*}
    (hd : 0 < d) (us : List (RowOp m rows w)) (x : Fin m → Bool)
    (A : Matrix (Fin rows) J (Rq q d)) (j : J) (k : Fin d) :
    (fun i => coeffEquiv hd
      (applyRowShears (us.map (fun u => u.step (Rq q d) x)) A i j) k) =
      applyRowShears (us.map (fun u => u.step (ZMod q) x))
        (fun i => coeffEquiv hd (A i j) k) := by
  induction us generalizing A with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, applyRowShears]
    rw [ih]
    apply congrArg (applyRowShears (us.map (fun v => v.step (ZMod q) x)))
    funext i
    have h := rowShear_coefficient hd u.target u.source (wordValue (x ∘ u.scalar)) A i j k
    by_cases hi : i = u.target
    · simpa [RowOp.step, rowShear, hi] using h
    · simp [RowOp.step, rowShear, hi]

end Quotient
end NuSeal.CompilerCompCircuit
