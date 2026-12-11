import Theoretical.Hierarchy.H2.H2SamplerCounting

namespace NPOracle.H2Lowness.ParityFilter.Probe

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert H2Closure.FirstAssignment
open AdaptiveSATBlocks (readTable readPair)

/-- A single machine generates a challenge and its proposed proof
together. Its input seed need not be recoverable from the challenge. -/
structure Sampler (D : Probe) where
  bits : Polynomial Nat
  draw : (m : Nat) → Nat → Transcript (bits.eval m) → Transcript (D.coins m) →
    Transcript (D.coins m) × Transcript (D.proof m)
  timed : ∀ {A : Type} {s : A → List Bool} {m t : A → Nat},
    Counts s m → Counts s t → ∀ (a : ∀ i, Transcript (bits.eval (m i)))
      (r : ∀ i, Transcript (D.coins (m i))),
    Writes s (fun i => List.ofFn (a i)) → Writes s (fun i => List.ofFn (r i)) →
    Writes s (fun i => List.ofFn (draw (m i) (t i) (a i) (r i)).1) ∧
    Writes s (fun i => List.ofFn (draw (m i) (t i) (a i) (r i)).2)

end NPOracle.H2Lowness.ParityFilter.Probe

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert H2Closure.FirstAssignment
open AdaptiveSATBlocks (readTable readPair)

variable {D : Probe} (G : Sampler D) (P : Polynomial Nat)

def tape (m t : Nat) (a : Transcript (G.bits.eval m)) (r : Transcript (D.coins m)) :=
  (G.draw m t a r).1

def run (m t : Nat) (a : Transcript (G.bits.eval m)) (r : Transcript (D.coins m)) :=
  let pair := G.draw m t a r
  D.test m t pair.1 pair.2

/-- Count distinct challenges for which the sampler supplies a
valid proof. Failures and duplicate successful outputs add no mass. -/
def hits (m t : Nat) :=
  ∃ a, Fintype.card (Transcript (D.coins m)) ≤
    P.eval m * eventCount _ (outputs (G.run m t a) (G.tape m t a))

def pick (m t : Nat) :=
  ∃ a, covered (light (G.run m t a) (G.tape m t a) (2 * P.eval m)) (2 * P.eval m)

theorem keep {m t : Nat} (ok : G.hits P m t) : G.pick P m t := by
  obtain ⟨a, many⟩ := ok
  exact ⟨a, cover _ (light_mass _ _ many)⟩

theorem support {m t : Nat} (picked : G.pick P m t) :
    Fintype.card (Transcript (D.coins m)) ≤ translations (D.coins m) (2 * P.eval m) *
      (2 * P.eval m) * eventCount _ (D.accepts m t) := by
  obtain ⟨a, pass⟩ := picked
  rw [mul_assoc]
  exact (covered_count _ pass).trans (Nat.mul_le_mul_left _ (image_bound _ _ _
    fun z good => ⟨(G.draw m t a z).2, good⟩))

variable {X : Type} {s : X → List Bool} {d l m t : X → Nat}

private theorem duplicate_timed (hd : Counts s d) (hl : Counts s l)
    (x : ∀ z, Transcript (l z * d z)) (hx : Writes s (fun z => List.ofFn (x z))) :
    Tests s (fun z => duplicate (x z)) := by
  let f (z : X) (i j : Fin (l z)) :=
    !(decide (i.val = j.val)) &&
      decide (List.ofFn (readTable (x z) i) = List.ofFn (readTable (x z) j))
  let k := fun z : Rows l => l z.1
  have col := Counts.column s l
  have left := Writes.subrow (hd.row l) (bits := fun z => x z.1) (hx.row l)
    (fun z => z.2) col
  have right := Writes.subrow ((hd.row l).row k) (bits := fun z => x z.1.1) ((hx.row l).row k)
    (fun z => z.2) (Counts.column (rowInput s l) k)
  have test : Tests (rowInput (rowInput s l) k) (fun z => f z.1.1 z.1.2 z.2) :=
    ((col.row k).equal (Counts.column _ k)).not.and ((left.row k).equalWord right)
  have some := Tests.some (hl.row l) (fun z j => f z.1 z.2 j) test
  refine (Tests.some hl (fun z i => decide (∃ j, f z i j = true)) some).same ?_
  intro z
  simp [duplicate, f]

private theorem guard_timed (hm : Counts s m) (ht : Counts s t)
    (a : ∀ z, Transcript (G.bits.eval (m z)))
    (r : ∀ z, Transcript (D.coins (m z)))
    (x : ∀ z, Transcript ((2 * P.eval (m z) + 1) * D.coins (m z)))
    (ha : Writes s (fun z => List.ofFn (a z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (hx : Writes s (fun z => List.ofFn (x z))) :
    Tests s (fun z => guard (G.run (m z) (t z) (a z)) (G.tape (m z) (t z) (a z)) (r z) (x z)) := by
  let k (z) := 2 * P.eval (m z) + 1
  have hk := ((Counts.constant s 2).mul (hm.eval P)).add (Counts.constant _ 1)
  have hd := (D.sizes hm).1
  have row := Writes.subrow (hd.row k) (bits := fun z => x z.1) (hx.row k)
    (fun z => z.2) (Counts.column s k)
  obtain ⟨hu, hv⟩ := G.timed (hm.row k) (ht.row k) (fun z => a z.1) _ (ha.row k) row
  have yes := D.timed (hm.row k) (ht.row k) _ _ hu hv
  have both := yes.and (hu.equalWord (hr.row k))
  exact (Tests.every hk (fun z i => G.run (m z) (t z) (a z) (readTable (x z) i) &&
      decide (List.ofFn (G.tape (m z) (t z) (a z) (readTable (x z) i)) = List.ofFn (r z))) both).not.or
    (duplicate_timed hd hk x hx)


private def check {d b k : Nat} (f : Transcript d → Bool) (tape : Transcript d → Transcript d)
    (x : Transcript (k * d)) (r : Transcript d) (v : Transcript (k * ((b+1)*d))) :=
  decide (∃ i : Fin k,
    let z := offset r (readTable x i)
    (f z && guard f tape (tape z) (readTable v i)) = true)

/-- A single universal string codes one proposed collision for each
translate. If none of them works, a light successful seed exists. -/
private theorem check_iff {d b k : Nat} (f : Transcript d → Bool)
    (tape : Transcript d → Transcript d) (x : Transcript (k*d)) (r : Transcript d) :
    (∀ v, check (b := b) f tape x r v = true) ↔
      ∃ i, light f tape b (offset r (readTable x i)) = true := by
  simp only [check, decide_eq_true_eq, Bool.and_eq_true, light, light_iff]
  constructor
  · intro all
    by_contra! bad
    have fail (i : Fin k) : ∃ c : Transcript ((b+1)*d),
        ¬(f (offset r (readTable x i)) = true ∧
          guard f tape (tape (offset r (readTable x i))) c = true) := by
      by_contra! pass
      exact (by
        have := bad i (pass (fun _ => false)).1
        obtain ⟨c, hc⟩ := this
        simpa [hc] using (pass c).2)
    choose c hc using fail
    obtain ⟨v, hv⟩ := table_onto_bits _ _ c
    obtain ⟨i, hi⟩ := all v
    rw [hv] at hi
    exact hc i hi
  · rintro ⟨i, yes, safe⟩ v
    exact ⟨i, yes, safe _⟩

private theorem check_timed (hm : Counts s m) (ht : Counts s t)
    (a : ∀ z, Transcript (G.bits.eval (m z)))
    (x : ∀ z, Transcript (translations (D.coins (m z)) (2 * P.eval (m z)) * D.coins (m z)))
    (r : ∀ z, Transcript (D.coins (m z)))
    (v : ∀ z, Transcript (translations (D.coins (m z)) (2 * P.eval (m z)) *
      ((2 * P.eval (m z) + 1) * D.coins (m z))))
    (ha : Writes s (fun z => List.ofFn (a z))) (hx : Writes s (fun z => List.ofFn (x z)))
    (hr : Writes s (fun z => List.ofFn (r z))) (hv : Writes s (fun z => List.ofFn (v z))) :
    Tests s (fun z => check (G.run (m z) (t z) (a z)) (G.tape (m z) (t z) (a z))
      (x z) (r z) (v z)) := by
  let k (z) := translations (D.coins (m z)) (2 * P.eval (m z))
  have hd := (D.sizes hm).1
  have hp := (Counts.constant s 2).mul (hm.eval P)
  have hk : Counts s k := hp.mul (hd.add (Counts.constant _ 1))
  let step (z) i := offset (r z) (readTable (x z) i)
  let coins (z) := G.tape (m z) (t z) (a z)
  let score (z) := G.run (m z) (t z) (a z)
  refine Tests.some hk (fun z i => score z (step z i) &&
    guard (score z) (coins z) (coins z (step z i)) (readTable (v z) i)) ?_
  have row := Writes.subrow (hd.row k) (bits := fun z => x z.1) (hx.row k)
    (fun z => z.2) (Counts.column s k)
  have tr := offset_timed (hd.row k) (fun z => r z.1) _ (hr.row k) row
  obtain ⟨out, proof⟩ := G.timed (hm.row k) (ht.row k) (fun z => a z.1) _ (ha.row k) tr
  have block := Writes.subrow (((hp.add (Counts.constant _ 1)).mul hd).row k)
    (bits := fun z => v z.1) (hv.row k) (fun z => z.2) (Counts.column s k)
  exact (D.timed (hm.row k) (ht.row k) _ _ out proof).and
    (G.guard_timed P (hm.row k) (ht.row k) _ _ _ (ha.row k) out block)
/-- The universal block supplies a point to cover and one proposed
collision of successful seeds for each translate. It never has to invert the sampler. -/
theorem uniform_initial (base : Nat → Nat) (cut : Nat) :
    InSigmaTwo (language (fun m t => (m < cut ∧ t = base m) ∨ (cut ≤ m ∧ G.pick P m t))) := by
  let d := fun n => D.coins (left n)
  let k := fun n => translations (d n) (2 * P.eval (left n))
  let l := fun n => k n * ((2 * P.eval (left n) + 1) * d n)
  let p := fun n => G.bits.eval (left n) + k n * d n
  let q := fun n => d n + l n
  let test (w : List Bool) (u : Transcript (p w.length)) (v : Transcript (q w.length)) :=
    let m := left w.length
    let t := right w.length
    let x := readPair (m := G.bits.eval m) (n := k w.length * d w.length) u
    let y := readPair (m := d w.length) (n := l w.length) v
    decide (w = List.replicate w.length true) &&
      (decide (m < cut ∧ t = base m) ||
        (decide (cut ≤ m) && check (G.run m t x.1) (G.tape m t x.1) x.2 y.1 y.2))
  have hm := (decode_counts (Writes.input (id : List Bool → List Bool)).length).1
  have hd := (D.sizes hm).1
  have hp := (Counts.constant _ 2).mul (hm.eval P)
  have hk := hp.mul (hd.add (Counts.constant _ 1))
  have hl := hk.mul ((hp.add (Counts.constant _ 1)).mul hd)
  refine UniformTwo.padded (p := p) (q := q) ((hm.eval G.bits).add (hk.mul hd))
    (hd.add hl) test ?_ ?_
  · intro X s w u v hw hu hv
    obtain ⟨hm', ht⟩ := decode_counts hw.length
    obtain ⟨ha, hx⟩ := Writes.blocks
      (n := fun z => k (w z).length * d (w z).length) (hm'.eval G.bits) hu
    obtain ⟨hr, hy⟩ := Writes.blocks
      (n := fun z => l (w z).length) (D.sizes hm').1 hv
    have b := G.check_timed P hm' ht _ _ _ _ ha hx hr hy
    exact (hw.equalWord hw.length).and
      ((Responder.initial_timed base cut hm' ht).or (((Counts.constant s cut).le hm').and b))
  · intro w
    constructor
    · rintro ⟨hw, early | ⟨ge, a, x, cover⟩⟩
      · refine ⟨fun _ => false, fun y => ?_⟩
        simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hw, .inl early⟩
      obtain ⟨u, hu⟩ := pair_onto_bits _ _ (a, x)
      refine ⟨u, fun y => ?_⟩
      simp only [test, hu, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hw, .inr ⟨ge, (check_iff _ _ _ _).mpr (cover _) _⟩⟩
    · rintro ⟨u, ok⟩
      let x := readPair (m := G.bits.eval (left w.length)) (n := k w.length * d w.length) u
      simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      refine ⟨(ok (fun _ => false)).1, ?_⟩
      apply or_iff_not_imp_left.mpr
      intro late
      refine ⟨((ok (fun _ => false)).2.resolve_left late).1, x.1, x.2, ?_⟩
      intro r
      apply (check_iff _ _ _ r).mp
      intro y
      obtain ⟨v, hv⟩ := pair_onto_bits _ _ (r, y)
      have z := ((ok v).2.resolve_left late).2
      rw [hv] at z
      exact z

theorem sound_cut (D : Probe) (S : Sampler D.direct) :
    ∃ cut, ∀ m ≥ cut, ∀ t, D.low m t → ¬ S.pick P m t := by
  have hm := (Writes.input (id : List Bool → List Bool)).length
  have hd := (D.direct.sizes hm).1
  have hp := (Counts.constant _ 2).mul (hm.eval P)
  obtain ⟨Q, bound⟩ := unary_bound
    (f := fun m => translations (D.direct.coins m) (2 * P.eval m) * (2 * P.eval m))
    ((hp.mul (hd.add (Counts.constant _ 1))).mul hp)
  obtain ⟨cut, enough⟩ := SemanticGraph.poly_lt_two_pow Q
  refine ⟨cut, fun m ge t bad picked => ?_⟩
  have lt : translations (D.direct.coins m) (2 * P.eval m) * (2 * P.eval m) < 3 ^ (m + 2) := by
    have small := (bound m).trans_lt (enough m ge)
    exact (show translations (D.direct.coins m) (2 * P.eval m) * (2 * P.eval m) < 2 ^ (m + 2) by omega).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have yes := S.support P picked
  have no := direct_sound bad
  have pos : 0 < eventCount _ (D.direct.accepts m t) := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at yes
    exact (Fintype.card_pos (α := Transcript (D.direct.coins m))).not_ge yes
  exact (Nat.mul_lt_mul_of_pos_right lt pos).not_ge (no.trans yes)

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler
