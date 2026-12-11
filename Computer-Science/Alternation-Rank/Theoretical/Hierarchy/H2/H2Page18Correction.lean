import Theoretical.Hierarchy.H2.H2Page18Guard
import Theoretical.LocalCert.LocalCertAMAM

/-! A version of the page 18 argument that works for unrestricted
two-sided advice. The prover may supply a fresh table. The last block
checks only for conflicting certificates in that table. -/

namespace NPOracle.H2Lowness.Page18

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed RawParityWitnessVerifierTM BinaryResidue
open AdaptiveSATBlocks (readPair readTable)

noncomputable section

open CertifiedCheck LocalCert

variable {O : List Bool → Prop} (K : Checker O) (P : AdviceTable)

def rounds (m : Nat) := P.length (bound K m) + (m+1) + (m+2)

def block (m : Nat) := fgmProof (K.coins.eval m) (sizeAt K P m (bound K m))

def publicBits (m : Nat) := rounds K P m * tapeSize K m
def answerBits (m : Nat) := P.length (bound K m) + rounds K P m * block K P m
def lastBits (m : Nat) := UniformCheck.refuterBits P (bound K m)

variable {m : Nat}

def replay (w : BoundedWord m) (b : Bool) (a : P.RowsAt (bound K m))
    (r : Transcript (tapeSize K m)) (z : Transcript (block K P m)) : Bool :=
  amplified K P false w.val b a (padCoinPrefix (coins_le K w.property) r)
    (padCoinPrefix (proof_le K P w.property) z)

def guard (w : BoundedWord m) (b : Bool) (r : Transcript (publicBits K P m))
    (y : Transcript (answerBits K P m)) (v : Transcript (lastBits K P m)) : Bool :=
  let i := readPair (m := P.length (bound K m)) (n := rounds K P m * block K P m) y
  UniformCheck.noConflict P (bound K m) i.1 v &&
    (List.ofFn fun j : Fin (rounds K P m) => replay K P w b i.1
      (readTable r j) (readTable i.2 j)).all id

/-- The order of the last two moves matters. One table must survive
every refutation. The response to a refutation cannot change the table. -/
theorem guard_iff (w : BoundedWord m) (b : Bool) (r : Transcript (publicBits K P m)) :
    (∃ y, ∀ v, guard K P w b r y v = true) ↔
    ∃ a, SafeAdvice P (bound K m) a ∧ ∀ j : Fin (rounds K P m),
      ∃ z, replay K P w b a (readTable r j) z = true := by
  constructor
  · rintro ⟨y,h⟩
    simp only [guard, Bool.and_eq_true] at h
    exact ⟨_, (UniformCheck.noConflict_iff P _ _).mp (fun v => (h v).1),
      (exists_table_iff _).mp ⟨_,(h (fun _ => false)).2⟩⟩
  · rintro ⟨a,safe,all⟩
    obtain ⟨p,hp⟩ := (exists_table_iff fun (i : Fin (rounds K P m)) z =>
      replay K P w b a (readTable r i) z).mpr all
    obtain ⟨y,hy⟩ := pair_onto_bits _ _ (a,p)
    refine ⟨y, fun v => ?_⟩
    simp only [guard, hy, Bool.and_eq_true, hp, and_true]
    exact (UniformCheck.noConflict_iff P _ a).mpr safe v

/-- The exact table can be fixed before both the word and the coins. -/
theorem common_table (ok : P.Correct O) (m : Nat) :
    ∃ a, SafeAdvice P (bound K m) a ∧ ∀ w : BoundedWord m, ∀ r, ∃ z,
      replay K P w (characteristic O w.val) a r z = true := by
  obtain ⟨a,ha⟩ := AdviceTable.exists_exact ok (bound K m)
  refine ⟨a,ha.strong,fun w r => ?_⟩
  have le : (cap K).eval w.val.length ≤ bound K m :=
    (nat_polynomial_eval_monotone _ w.property).trans (Nat.le_add_left _ _)
  obtain ⟨z,hz⟩ := exact_complete K P le ha (padCoinPrefix (coins_le K w.property) r)
  obtain ⟨y,hy⟩ := prefix_onto (proof_le K P (m := bound K m) w.property) z
  exact ⟨y,by unfold replay; rw [hy]; exact hz⟩

theorem guard_complete (ok : P.Correct O) (w : BoundedWord m)
    (r : Transcript (publicBits K P m)) :
    ∃ y, ∀ v, guard K P w (characteristic O w.val) r y v = true := by
  obtain ⟨a,safe,all⟩ := common_table K P ok m
  exact (guard_iff K P w _ r).mpr ⟨a,safe,fun _ => all _ _⟩

private def miss (i : P.RowsAt (bound K m) × Transcript (m+1)) (r : Transcript (tapeSize K m)) :=
  let w := PaddedBatch.Decode.address m i.2
  SafeAdvice P (bound K m) i.1 ∧ ∃ z, replay K P w (!characteristic O w.val) i.1 r z = true

private theorem miss_bound (i : P.RowsAt (bound K m) × Transcript (m+1)) :
    2 * eventCount _ (miss K P i) ≤ Fintype.card (Transcript (tapeSize K m)) := by
  let w := PaddedBatch.Decode.address m i.2
  by_cases safe : SafeAdvice P (bound K m) i.1
  · have base := safe_sound K P (w := w.val) (b := !characteristic O w.val) safe (by simp)
    have pad := RandomQuery.prefix_bound (coins_le K w.property) _ 4 base
    refine (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans
      ((Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans pad)
    rintro r ⟨_,z,hz⟩
    exact ⟨_,hz⟩
  have none : miss K P i = fun _ => False := by funext r; simp [miss,safe]
  simp [none,eventCount]

private theorem union {I : Type} [Fintype I] [Nonempty I] {d k q : Nat}
    (bad : I → Transcript d → Prop) (risk : Transcript (k*d) → Prop)
    (small : ∀ i, 2 * eventCount _ (bad i) ≤ Fintype.card (Transcript d))
    (card : 2^k = Fintype.card I * q)
    (step : ∀ ts, risk ts → ∃ i, ∀ j : Fin k, bad i (readTable ts j)) :
    q * eventCount _ risk ≤ Fintype.card (Transcript (k*d)) := by
  have h := OracleDecision.repeated_union 2 k bad small
  rw [card,mul_assoc] at h
  rw [← eventCount_equiv (tableEquiv k d), ← Fintype.card_congr (tableEquiv k d),
    Fintype.card_fun, Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
    (Nat.le_of_mul_le_mul_left h (Fintype.card_pos (α := I)))
  intro ts ht
  simpa only [readTable_tableEquiv] using step _ ht

/-- The adversary sees the whole tape before choosing a word, a safe
table, and the individual certificates. Even this event is rare. -/
theorem guard_sound (m : Nat) :
    2 ^ (m+2) * eventCount (Transcript (publicBits K P m)) (fun r =>
      ∃ w : BoundedWord m, ∃ y, ∀ v, guard K P w (!characteristic O w.val) r y v = true)
      ≤ Fintype.card (Transcript (publicBits K P m)) := by
  refine union (k := rounds K P m) (miss K P (m := m)) _ (miss_bound K P) ?_ ?_
  · simp [rounds, pow_add, AdviceTable.RowsAt, Transcript, mul_assoc]
  · rintro ts ⟨w,h⟩
    obtain ⟨a, safe, good⟩ := (guard_iff K P w _ _).mp h
    obtain ⟨u,hu⟩ := PaddedBatch.Decode.address_onto m w
    refine ⟨(a,u),fun j => ?_⟩
    simp only [miss,hu]
    exact ⟨safe,good j⟩

variable {X : Type} {s : X → List Bool} {M : X → Nat}

theorem guard_sizes (hm : Counts s M) :
    Counts s (fun x => publicBits K P (M x)) ∧ Counts s (fun x => answerBits K P (M x)) ∧
    Counts s (fun x => lastBits K P (M x)) := by
  have hn := (sizes K P hm).1
  have hp := hn.eval P.proofSize
  have hl := (hn.add (Counts.constant _ 1)).mul (hn.eval P.advice)
  have hk := (hl.add (hm.add (Counts.constant _ 1))).add (hm.add (Counts.constant _ 2))
  have ht := hm.eval K.time
  obtain ⟨hr,hz⟩ := fgm_counts (hm.eval K.coins) (ht.add (ht.mul hp))
  exact ⟨hk.mul hr, hl.add (hk.mul hz), (hn.add (Counts.constant _ 1)).add (hp.add hp)⟩

theorem guard_clock (hm : Counts s M) (w : ∀ x, BoundedWord (M x))
    (hw : Writes s (fun x => (w x).val)) {b : X → Bool} (hb : Tests s b)
    (r : ∀ x, Transcript (publicBits K P (M x))) (hr : Writes s (fun x => List.ofFn (r x)))
    (y : ∀ x, Transcript (answerBits K P (M x))) (hy : Writes s (fun x => List.ofFn (y x)))
    (v : ∀ x, Transcript (lastBits K P (M x))) (hv : Writes s (fun x => List.ofFn (v x))) :
    Tests s (fun x => guard K P (w x) (b x) (r x) (y x) (v x)) := by
  let k x := rounds K P (M x)
  have hn := (sizes K P hm).1
  have hp := hn.eval P.proofSize
  have hl := (hn.add (Counts.constant _ 1)).mul (hn.eval P.advice)
  have hk := (hl.add (hm.add (Counts.constant _ 1))).add (hm.add (Counts.constant _ 2))
  have ht := hm.eval K.time
  have hu := hw.length.eval K.time
  obtain ⟨hf, he⟩ := fgm_counts (hm.eval K.coins) (ht.add (ht.mul hp))
  obtain ⟨hr0, hz0⟩ := fgm_counts (hw.length.eval K.coins) (hu.add (hu.mul hp))
  obtain ⟨ha,hz⟩ := Writes.blocks (n := fun x => k x * block K P (M x)) hl hy
  have auth := UniformCheck.challenge_writer P hn _ ha v hv
  have col := Counts.column s k
  have ri := Writes.subrow (m := fun x : Rows k => k x.1) (hf.row k) (hr.row k) (fun x => x.2) col
  have zi := Writes.subrow (m := fun x : Rows k => k x.1) (he.row k) (hz.row k) (fun x => x.2) col
  have coin := prefix_writer (hr0.row k) (fun x => coins_le K (w x.1).property) _ ri
  have ans := prefix_writer (hz0.row k)
    (fun x => proof_le K P (m := bound K (M x.1)) (w x.1).property) _ zi
  exact auth.and (Tests.allBits hk _ (amplified_writer K P (hn.row k) false
    (hw.row k) (hb.row k) _ (ha.row k) _ coin _ ans))

def question (n : Nat) (w : List Bool) (b : Bool) (r z v : List Bool) :=
  frame (List.replicate n true) (frame w (b :: frame r (frame z v)))

private structure Task (c p d : Polynomial Nat) where
  n : Nat
  w : BoundedWord n
  b : Bool
  r : Transcript (c.eval n)
  y : Transcript (p.eval n)
  v : Transcript (d.eval n)

private def Task.src {c p d : Polynomial Nat} (x : Task c p d) :=
  question x.n x.w.val x.b (List.ofFn x.r) (List.ofFn x.y) (List.ofFn x.v)

private theorem machine (c p d : Polynomial Nat)
    (hc : ∀ n, publicBits K P n ≤ c.eval n) (hp : ∀ n, answerBits K P n ≤ p.eval n)
    (hd : ∀ n, lastBits K P n ≤ d.eval n) :
    ∃ V : Generator, ∀ x : Task c p d, V.generate x.src =
      [guard K P x.w x.b (padCoinPrefix (hc _) x.r)
        (padCoinPrefix (hp _) x.y) (padCoinPrefix (hd _) x.v)] := by
  let s := @Task.src c p d
  obtain ⟨hn,h⟩ := read_frame (w := fun x : Task c p d => List.replicate x.n true)
    (r := fun x => frame x.w.val (x.b :: frame (List.ofFn x.r)
      (frame (List.ofFn x.y) (List.ofFn x.v)))) (Writes.input s)
  obtain ⟨hw,h'⟩ := read_frame (w := fun x : Task c p d => x.w.val)
    (r := fun x => x.b :: frame (List.ofFn x.r) (frame (List.ofFn x.y) (List.ofFn x.v))) h
  obtain ⟨hr,h''⟩ := read_frame (w := fun x : Task c p d => List.ofFn x.r)
    (r := fun x => frame (List.ofFn x.y) (List.ofFn x.v)) (h'.drop (Counts.constant _ 1))
  obtain ⟨hy,hv⟩ := read_frame (w := fun x : Task c p d => List.ofFn x.y)
    (r := fun x => List.ofFn x.v) h''
  have count : Counts s Task.n := hn
  obtain ⟨cr,cy,cv⟩ := guard_sizes K P count
  exact guard_clock K P count Task.w hw (b := Task.b) h'.head
    _ (prefix_writer cr (fun _ => hc _) Task.r hr)
    _ (prefix_writer cy (fun _ => hp _) Task.y hy)
    _ (prefix_writer cv (fun _ => hd _) Task.v hv)

def accepts (V : Generator) (p d : Polynomial Nat) (n : Nat) (w : List Bool) (b : Bool)
    (r : List Bool) : Prop :=
  ∃ z : Transcript (p.eval n), ∀ v : Transcript (d.eval n),
    V.generate (question n w b r (List.ofFn z) (List.ofFn v)) = [true]

/-- A corrected public-coin statement under the original checkability
and advice hypotheses. The prover supplies a fresh table and has
perfect completeness. The extra universal block tests that table for
conflicts. Soundness holds simultaneously for every word through n. -/
theorem corrected (check : UniformCheckable O) (advice : TwoSidedAdvice O) :
    ∃ (V : Generator) (c p d : Polynomial Nat), ∀ n,
      (∀ (w : BoundedWord n) (r : Transcript (c.eval n)),
        accepts V p d n w.val (characteristic O w.val) (List.ofFn r)) ∧
      2^(n+2) * eventCount (Transcript (c.eval n)) (fun r => ∃ w : BoundedWord n,
        accepts V p d n w.val (!characteristic O w.val) (List.ofFn r))
        ≤ Fintype.card (Transcript (c.eval n)) := by
  obtain ⟨J⟩ := checker_exists check
  obtain ⟨Q,ok⟩ := AdviceTable.obtain_table advice
  obtain ⟨cr,cy,cv⟩ := guard_sizes J Q (Writes.input id).length
  obtain ⟨c,hc⟩ := unary_bound (f := publicBits J Q) cr
  obtain ⟨p,hp⟩ := unary_bound (f := answerBits J Q) cy
  obtain ⟨d,hd⟩ := unary_bound (f := lastBits J Q) cv
  obtain ⟨V,run⟩ := machine J Q c p d hc hp hd
  refine ⟨V,c,p,d,fun n => ?_⟩
  have iff (w : BoundedWord n) (b : Bool) (r : Transcript (c.eval n)) :
      accepts V p d n w.val b (List.ofFn r) ↔
        ∃ y, ∀ v, guard J Q w b (padCoinPrefix (hc n) r) y v = true := by
    constructor
    · rintro ⟨z,pass⟩
      refine ⟨padCoinPrefix (hp n) z,fun v => ?_⟩
      obtain ⟨u,rfl⟩ := prefix_onto (hd n) v
      exact (List.cons.inj ((run ⟨n,w,b,r,z,u⟩).symm.trans (pass u))).1
    · rintro ⟨y,pass⟩
      obtain ⟨z,rfl⟩ := prefix_onto (hp n) y
      refine ⟨z,fun v => ?_⟩
      exact (run ⟨n,w,b,r,z,v⟩).trans (congrArg (· :: []) (pass _))
  constructor
  · exact fun w r => (iff w _ r).mpr (guard_complete J Q ok w _)
  · refine le_trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
      (RandomQuery.prefix_bound (hc n) _ _ (guard_sound J Q n))
    exact fun r ⟨w,pass⟩ => ⟨w,(iff w _ r).mp pass⟩

end
end NPOracle.H2Lowness.Page18
