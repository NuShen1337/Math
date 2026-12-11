import Theoretical.Hierarchy.H2.H2DynamicAdvice
import Theoretical.Hierarchy.Toda.TodaSource

namespace NPOracle.H2Closure.DeterministicAdvice

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  TodaExistential.Timed BitOracleCount H2Lowness AdaptiveSATBlocks BatchAdvice
open PaddedBatch

noncomputable section

variable {L : List Bool → Prop}

/-- Pack all advice strings up to a common cap. Each row has the same
polynomial width, but the evaluator reads just the prefix it needs. -/
structure Bounded (L : List Bool → Prop) where
  size : Nat → Nat
  clock : ∀ {Z : Type} {s : Z → List Bool} {m : Z → Nat}, Counts s m →
    Counts s (fun z => size (m z))
  run : ∀ {m}, Transcript (size m) → BoundedWord m → Bool
  timed : ∀ {Z : Type} {s : Z → List Bool} {m : Z → Nat}, Counts s m →
    ∀ (a : ∀ z, Transcript (size (m z))) (w : ∀ z, BoundedWord (m z)),
      Writes s (fun z => List.ofFn (a z)) → Writes s (fun z => (w z).val) →
      Tests s (fun z => run (a z) (w z))
  correct : ∀ m, ∃ a, ∀ w : BoundedWord m, run a w = characteristic L w.val

theorem bounded (h : DeterministicAdvice L) : Nonempty (Bounded L) := by
  obtain ⟨len, hlen, f, timed, works⟩ := h
  obtain ⟨p, hp⟩ := unary_bound hlen
  let idx {m} (w : BoundedWord m) : Fin (m + 1) := ⟨w.val.length, Nat.lt_succ_of_le w.property⟩
  have fits {m} (w : BoundedWord m) : len w.val.length ≤ p.eval m :=
    (hp _).trans (nat_polynomial_eval_monotone _ w.property)
  let size := fun m => (m + 1) * p.eval m
  let run {m} (a : Transcript (size m)) (w : BoundedWord m) :=
    f _ w.val.get (padCoinPrefix (fits w) (readTable a (idx w)))
  refine ⟨⟨size, fun hm => (hm.add (Counts.constant _ 1)).mul (hm.eval p), @run, ?_, ?_⟩⟩
  · intro Z s m hm a w ha hw
    have hrow := Writes.subrow (hm.eval p) (bits := a) ha (fun z => idx (w z)) hw.length
    have hr := hlen.pull (fun z => (w z).val) hw
    have pref := prefix_writer hr (fun z => fits (w z)) _ hrow
    exact timed hw.length (fun z => (w z).val.get) _ (hw.eq fun z => by simp) pref
  · intro m
    have row (i : Fin (m + 1)) : ∃ a : Transcript (p.eval m), ∀ x : Transcript i.val,
        f i.val x (padCoinPrefix ((hp i.val).trans
          (nat_polynomial_eval_monotone p (Nat.le_of_lt_succ i.isLt))) a) =
          characteristic L (List.ofFn x) := by
      obtain ⟨a, ha⟩ := works i.val
      obtain ⟨b, hb⟩ := prefix_onto ((hp i.val).trans
        (nat_polynomial_eval_monotone p (Nat.le_of_lt_succ i.isLt))) a
      exact ⟨b, fun x => by rw [hb]; exact ha x⟩
    choose rows correct using row
    obtain ⟨a, eq⟩ := table_onto_bits _ _ rows
    refine ⟨a, fun w => ?_⟩
    have e := correct (idx w) w.val.get
    rw [List.ofFn_get] at e
    simp only [run, eq]
    exact e

private theorem query_timed (S : Source) {Z : Type} {s : Z → List Bool} {m : Z → Nat}
    (x : ∀ z, Transcript (m z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (t : ∀ z, Transcript (S.coins.eval (m z))) (ht : Writes s (fun z => List.ofFn (t z))) :
    Writes s (fun z => (S.ask (x z) (t z)).val) := by
  have inp : Writes s (fun z => beforeInput (List.ofFn (x z)) (t z)) :=
    (hx.length.unary.append hx).append ht
  exact (inp.map (show Computes S.gen.generate from ⟨S.gen, rfl⟩)).eq
    (fun _ => (S.ask_exact _ _).symm)

/-- Fix the Toda reduction tapes once per length. The very same advice
for parity then evaluates every word asked by every copy on every input. -/
theorem ph (hp : DeterministicAdvice parityLanguage) (hl : InPH L) :
    DeterministicAdvice L := by
  obtain ⟨D⟩ := hp.bounded
  obtain ⟨S, red⟩ := Source.of_ph hl
  let len := fun n => S.seedBits n + D.size (S.cap n)
  let test (n : Nat) (x : Transcript n) (a : Transcript (len n)) :=
    let pair := readPair (m := S.seedBits n) (n := D.size (S.cap n)) a
    TodaExistential.majority (r := TodaExistential.rounds n) fun i =>
      D.run pair.2 (S.ask x (readTable pair.1 i))
  have sizes {Z : Type} {s : Z → List Bool} {m : Z → Nat} (hm : Counts s m) :
      Counts s (fun z => TodaExistential.rounds (m z)) ∧
      Counts s (fun z => Source.copies (m z)) ∧ Counts s (fun z => S.seedBits (m z)) ∧
      Counts s (fun z => S.cap (m z)) := by
    have rnd := (Counts.constant s 8).mul (hm.add (Counts.constant _ 4))
    have c := (Counts.constant s 2).mul rnd
    exact ⟨rnd, c, c.mul (hm.eval S.coins), hm.eval _⟩
  refine ⟨len, ?_, test, ?_, ?_⟩
  · obtain ⟨_, _, hs, hc⟩ := sizes (Writes.input (id : List Bool → List Bool)).length
    exact hs.add (D.clock hc)
  · intro Z s m hm x a hx ha
    let r := fun z => Source.copies (m z)
    obtain ⟨hr, hc, hs, hb⟩ := sizes hm
    obtain ⟨ht, hd⟩ := Writes.blocks (n := fun z => D.size (S.cap (m z))) hs ha
    have seed := Writes.subrow ((hm.eval S.coins).row r)
      (bits := fun z => (readPair (m := S.seedBits (m z.1)) (n := D.size (S.cap (m z.1))) (a z.1)).1)
      (ht.row r) (fun z => z.2) (Counts.column s r)
    have ask := query_timed S (fun z : Rows r => x z.1) (hx.row r) _ seed
    let v := fun z (i : Fin (r z)) =>
      let pair := readPair (m := S.seedBits (m z)) (n := D.size (S.cap (m z))) (a z)
      D.run pair.2 (S.ask (x z) (readTable pair.1 i))
    have bits : Tests (rowInput s r) (fun z => v z.1 z.2) :=
      D.timed (hb.row r) _ _ (hd.row r) ask
    refine (hr.lt (Counts.bits hc v bits)).same fun z => ?_
    change decide (_ < countBits (v z)) = TodaExistential.majority (r := TodaExistential.rounds (m z)) (v z)
    simp only [countBits, List.sum_ofFn, TodaExistential.majority]
    rfl
  · intro n
    obtain ⟨t, good⟩ := S.simultaneous red n
    obtain ⟨a, ha⟩ := D.correct (S.cap n)
    obtain ⟨b, hb⟩ := table_onto_bits _ _ t
    obtain ⟨d, hd⟩ := pair_onto_bits (S.seedBits n) (D.size (S.cap n)) (b, a)
    have parity (w : List Bool) : characteristic parityLanguage w = wordCircuitParity w := by
      rw [Bool.eq_iff_iff]
      exact @decide_eq_true_iff (parityLanguage w) (Classical.propDecidable _)
    refine ⟨d, fun x => ?_⟩
    simp only [test, hd, hb, ha, parity]
    exact good x

end
end NPOracle.H2Closure.DeterministicAdvice
