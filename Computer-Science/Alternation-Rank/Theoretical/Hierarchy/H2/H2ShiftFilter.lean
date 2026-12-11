import Theoretical.Hierarchy.H2.H2ParityTally
import Theoretical.Hierarchy.Advice.ShiftBatch

namespace NPOracle.H2Lowness.ParityFilter.Probe

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue ShiftBatch
open AdaptiveSATBlocks (readPair)

variable {D : Probe}

/-- The first quantifier fixes a short string. Once it is fixed the
reply on each translated tape must be computable in polynomial time. -/
structure Responder (D : Probe) where
  bits : Polynomial Nat
  reply : (m : Nat) → Nat → Transcript (bits.eval m) → Transcript (D.coins m) →
    Transcript (D.proof m)
  timed : ∀ {A : Type} {s : A → List Bool} {m t : A → Nat},
    Counts s m → Counts s t → ∀ (a : ∀ i, Transcript (bits.eval (m i)))
      (r : ∀ i, Transcript (D.coins (m i))),
    Writes s (fun i => List.ofFn (a i)) → Writes s (fun i => List.ofFn (r i)) →
    Writes s (fun i => List.ofFn (reply (m i) (t i) (a i) (r i)))

namespace Responder
variable (R : Responder D)

def run (m t : Nat) (a : Transcript (R.bits.eval m)) (r : Transcript (D.coins m)) :=
  D.test m t r (R.reply m t a r)

def succeeds (m t : Nat) : Prop :=
  ∃ a, 3 * eventCount _ (fun r => R.run m t a r ≠ true) ≤ Fintype.card (Transcript (D.coins m))

private def shifted {d : Nat} (f : Transcript d → Bool)
    (x : Transcript (rows d * span d)) (y : Transcript (span d)) :
    Transcript (rows d * trials d) :=
  fun i => f (offset x y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

def pick (m t : Nat) : Prop :=
  ∃ a, ∃ x, ∀ y, decision (D.coins m) true (shifted (R.run m t a) x y) = true

theorem keep {m t : Nat} (ok : R.succeeds m t) : R.pick m t := by
  obtain ⟨a, h⟩ := ok
  exact ⟨a, (shift_iff _ _ h true).mp rfl⟩

theorem reject {m t : Nat} (low : D.low m t) : ¬ R.pick m t := by
  rintro ⟨a, x, hx⟩
  have err : 3 * eventCount _ (fun r => R.run m t a r ≠ false) ≤
      Fintype.card (Transcript (D.coins m)) := by
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)).trans low
    exact ⟨_, Bool.eq_true_of_not_eq_false hr⟩
  exact (by decide : true ≠ false) ((shift_iff _ _ err true).mpr ⟨x, hx⟩)

private theorem matrix {A : Type} {s : A → List Bool} {m t : A → Nat}
    (hm : Counts s m) (ht : Counts s t)
    (a : ∀ z, Transcript (R.bits.eval (m z)))
    (x : ∀ z, Transcript (rows (D.coins (m z)) * span (D.coins (m z))))
    (y : ∀ z, Transcript (span (D.coins (m z))))
    (ha : Writes s (fun z => List.ofFn (a z))) (hx : Writes s (fun z => List.ofFn (x z)))
    (hy : Writes s (fun z => List.ofFn (y z))) :
    Tests s (fun z => decision (D.coins (m z)) true (shifted (R.run (m z) (t z) (a z)) (x z) (y z))) := by
  have hd := (D.sizes hm).1
  refine decision_writer hd (b := fun _ => true) (Writes.fixed s [true]) _ ?_
  apply Writes.digits ((height hd).mul (repetitions hd))
  let n := fun z => rows (D.coins (m z)) * trials (D.coins (m z))
  let d := fun z : Rows n => D.coins (m z.1)
  let k := fun z : Rows n => (show Fin (rows (d z) * trials (d z)) from z.2)
  have col := Counts.column s n
  have i := Counts.prodLeft (m := fun z => rows (d z)) (i := k) col (repetitions (hd.row n))
  have j := Counts.prodRight (m := fun z => rows (d z)) (i := k) col (repetitions (hd.row n))
  have tape := offset_writer (hd.row n) (fun z => x z.1) (fun z => y z.1)
    (fun z => (finProdFinEquiv.symm (k z)).1) (fun z => (finProdFinEquiv.symm (k z)).2)
    (hx.row n) (hy.row n) i j
  have reply := R.timed (hm.row n) (ht.row n) (fun z => a z.1) _ (ha.row n) tape
  exact D.timed (hm.row n) (ht.row n) _ _ tape reply

theorem initial_timed (base : Nat → Nat) (k : Nat) {A : Type} {s : A → List Bool}
    {m t : A → Nat} (hm : Counts s m) (ht : Counts s t) :
    Tests s (fun z => decide (m z < k ∧ t z = base (m z))) := by
  induction k with
  | zero =>
    refine (show Tests s (fun _ => false) from Writes.fixed s [false]).same ?_
    intro z
    simp
  | succ k ih =>
    refine (ih.or ((hm.equal (Counts.constant s k)).and
      (ht.equal (Counts.constant s (base k))))).same ?_
    intro z
    by_cases h : m z = k
    · simp [h]
    · have he : m z < k + 1 ↔ m z < k := by omega
      simp [he, h]

/-- A finite initial segment can be hardcoded into the machine. -/
theorem uniform_initial (base : Nat → Nat) (k : Nat) :
    InSigmaTwo (language (fun m t => (m < k ∧ t = base m) ∨ R.pick m t)) := by
  let d := fun n => D.coins (left n)
  let p := fun n => R.bits.eval (left n) + rows (d n) * span (d n)
  let q := fun n => span (d n)
  let test (w : List Bool) (u : Transcript (p w.length)) (y : Transcript (q w.length)) :=
    let pair := readPair (m := R.bits.eval (left w.length))
      (n := rows (d w.length) * span (d w.length)) u
    decide (w = List.replicate w.length true) &&
      (decide (left w.length < k ∧ right w.length = base (left w.length)) ||
      decision (d w.length) true
        (shifted (R.run (left w.length) (right w.length) pair.1) pair.2 y))
  have hm := (decode_counts (Writes.input (id : List Bool → List Bool)).length).1
  have hd := (D.sizes hm).1
  refine UniformTwo.padded (p := p) (q := q)
    ((hm.eval R.bits).add ((height hd).mul (width hd))) (width hd) test ?_ ?_
  · intro A s w u y hw hu hy
    obtain ⟨hl, hr⟩ := decode_counts hw.length
    obtain ⟨ha, hx⟩ := Writes.blocks
      (n := fun z => rows (d (w z).length) * span (d (w z).length)) (hl.eval R.bits) hu
    exact (hw.equalWord hw.length).and
      ((initial_timed base k hl hr).or (R.matrix hl hr _ _ y ha hx hy))
  · intro w
    constructor
    · rintro ⟨hw, h | ⟨a, x, ok⟩⟩
      · refine ⟨fun _ => false, fun y => ?_⟩
        simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hw, .inl h⟩
      obtain ⟨u, hu⟩ := pair_onto_bits _ _ (a, x)
      refine ⟨u, fun y => ?_⟩
      simp only [test, hu, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hw, .inr (ok y)⟩
    · rintro ⟨u, ok⟩
      simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      refine ⟨(ok (fun _ => false)).1, ?_⟩
      apply or_iff_not_imp_left.mpr
      intro no
      exact ⟨_, _, fun y => (ok y).2.resolve_left no⟩

theorem uniform : InSigmaTwo (language R.pick) := by
  simpa only [Nat.not_lt_zero, false_and, false_or] using R.uniform_initial (fun _ => 0) 0

end Responder
end NPOracle.H2Lowness.ParityFilter.Probe

namespace NPOracle.H2Lowness.ParityFilter.Probe

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue

/-- Make the search problem total at every high threshold. -/
def totalize (D : Probe) : Probe where
  coins m := fgmCoins (D.coins m)
  proof m := fgmProof (D.coins m) (D.proof m)
  test := D.amplified
  sizes := by
    intro A s m hm
    obtain ⟨hc, hp⟩ := D.sizes hm
    exact fgm_counts hc hp
  timed := D.amplified_timed

theorem totalize_low (D : Probe) {m t : Nat} (bad : D.low m t) :
    D.totalize.low m t :=
  (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans (D.sound bad)

theorem totalize_complete (D : Probe) {m t : Nat} (ok : D.high m t) :
    ∀ r, D.totalize.accepts m t r := D.complete ok

end NPOracle.H2Lowness.ParityFilter.Probe

namespace NPOracle.H2Closure

open BitOracleCount TodaExistential.Timed H2Lowness H2Lowness.ParityFilter

/-- Shift coverage gives a uniform, safe threshold filter for each
polynomial-time response algorithm. Success is needed only at the
lower endpoint and only on two thirds of the reference tapes. -/
theorem parity_shift_filter (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base : Nat → Nat) (D : Probe),
      (∀ m, base m < tags.eval m ∧ full m (base m) ∧ ∀ r, D.accepts m (base m) r) ∧
      (∀ L, InPH L → Uses tags full L) ∧
      ∀ R : D.Responder, InSigmaTwo (language R.pick) ∧
        (∀ m t, R.pick m t → full m t) ∧
        (∀ m, R.succeeds m (base m) → R.pick m (base m)) ∧
        (∀ k, (∀ m, k ≤ m → R.pick m (base m)) → H2Collapse) := by
  obtain ⟨B, full, base, D, high, low, _, keep, _, core⟩ := parity_sampling_window h
  refine ⟨B, full, base, D.totalize,
    fun m => ⟨(keep m).1, (keep m).2, D.totalize_complete (high m)⟩, ?_, ?_⟩
  · intro L hl
    exact (core L hl).1 full (fun _ _ h => h)
      (fun m => ⟨⟨_, (keep m).1⟩, le_rfl, (keep m).2⟩)
  · intro R
    have safe (m t : Nat) (ok : R.pick m t) : full m t := by
      by_contra nf
      exact R.reject (D.totalize_low (low m t nf)) ok
    refine ⟨R.uniform, safe, fun _ => R.keep, ?_⟩
    intro k hit
    apply h2_collapse_of_lower h
    intro L hl
    refine discharge ((core L hl).1 _ ?_ ?_) (R.uniform_initial base k)
    · rintro m t (⟨_, rfl⟩ | hp)
      · exact (keep m).2
      · exact safe m t hp
    · intro m
      refine ⟨⟨_, (keep m).1⟩, le_rfl, ?_⟩
      exact (lt_or_ge m k).imp (fun lt => ⟨lt, rfl⟩) (hit m)

/-- If H2 fails, the total reference search problem defeats every
polynomial-time responder with polynomial advice at arbitrarily large
lengths. The threshold is supplied to the responder. -/
theorem parity_search_obstruction (h : InBPPNPBatch parityLanguage) (fail : ¬ H2Collapse) :
    ∃ (tags : Polynomial Nat) (base : Nat → Nat) (D : Probe),
      (∀ m, base m < tags.eval m ∧ ∀ r, D.accepts m (base m) r) ∧
      ∀ R : D.Responder, ∀ k, ∃ m, k ≤ m ∧ ¬ R.succeeds m (base m) := by
  obtain ⟨tags, _, base, D, total, _, filter⟩ := parity_shift_filter h
  refine ⟨tags, base, D, fun m => ⟨(total m).1, (total m).2.2⟩, ?_⟩
  intro R k
  by_contra! ok
  exact fail ((filter R).2.2.2 k fun m ge => R.keep (ok m ge))

end NPOracle.H2Closure
