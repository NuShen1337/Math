import Theoretical.Reverse.ReverseGameR2Emit
import Theoretical.Reverse.ReverseGameR3
import Theoretical.Rank.RankThresholdSearch
import Theoretical.Rank.RankOracleTime

namespace NPOracle.BitEmit

open ThresholdEncoding ActualRankEncoding SATQueryCertificate ProjectionBucket ReverseGame

variable {A : Type} {s : A → List Bool}

/-! ### Reusable helpers for `encodeSigns`, `zeros`, `lowBits` resize, and `run I.system` -/

theorem encodeNat_zero_eq : encodeNat 0 = [] :=
  List.length_eq_zero_iff.mp (by rw [encodeNat_length]; rfl)

theorem Writes.zeros {n : A → Nat} (hn : Counts s n) :
    Writes s (fun a => List.replicate (n a) false) :=
  (Writes.digits hn (fun a _ => false) (Tests.fixed _ false)).eq fun _ => by simp

theorem Writes.lowBits_resize {k n m : A → Nat}
    (hn : Counts s n)
    (hw : Writes s (fun a => lowBits (k a) (m a)))
    (hfit : ∀ a, m a < 2 ^ k a) :
    Writes s (fun a => lowBits (n a) (m a)) := by
  refine ((hw.append (Writes.zeros hn)).take hn).eq fun a => ?_
  apply List.ext_getElem
  · simp [lowBits]
  · intro i h1 h2
    simp only [lowBits, List.length_ofFn] at h2
    simp only [List.getElem_take, lowBits, List.getElem_ofFn]
    by_cases hik : i < k a
    · rw [List.getElem_append_left (by simp [hik])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_replicate]
      exact (Nat.testBit_lt_two_pow ((hfit a).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem Writes.gameSigns {r q₁ q₂ a₁ a₂ : A → Nat}
    (hr : Counts s r) (hq1 : Counts s q₁) (hq2 : Counts s q₂)
    (ha1 : Counts s a₁) (ha2 : Counts s a₂) :
    Writes s (fun x => encodeSigns (ReverseGame.gameSigns (r x) (q₁ x) (q₂ x) (a₁ x) (a₂ x))) := by
  let c := fun x => r x + 1
  let f := fun x => 1 + (q₁ x + q₂ x)
  let aa := fun x => 2 * a₁ x + 2 * a₂ x
  let n := fun x => gameQueryCount (r x) (q₁ x) (q₂ x) (a₁ x) (a₂ x)
  have hc : Counts s c := hr.add (Counts.constant s 1)
  have hf : Counts s f := (Counts.constant s 1).add (hq1.add hq2)
  have ha : Counts s aa := ((Counts.constant s 2).mul ha1).add ((Counts.constant s 2).mul ha2)
  have hn : Counts s n := hc.add (hf.add ha)
  have hnn := hn.mul hn
  let m := fun x => n x * n x
  have hnr := hn.row m; have hcr := hc.row m; have hfr := hf.row m
  have hq1r := hq1.row m
  have h2a1r := ((Counts.constant s 2).mul ha1).row m
  have hslot := Counts.column s m
  have hi := hslot.div hnr; have hj := hslot.mod hnr
  have hcf := hcr.add hfr
  have hguard : Tests (rowInput s m) (fun z =>
      let i := z.2.val / n z.1; let j := z.2.val % n z.1
      decide (j < i) && decide (c z.1 + f z.1 ≤ i) &&
        (decide (c z.1 ≤ j) && decide (j < c z.1 + f z.1)) &&
        (if j - c z.1 = 0 then true
         else if i - (c z.1 + f z.1) < 2 * a₁ z.1 then decide (j - c z.1 < 1 + q₁ z.1)
         else decide (1 + q₁ z.1 ≤ j - c z.1))) := by
    have hjc := hj.sub hcr; have hicf := hi.sub hcf
    have h1q1 := (Counts.constant _ 1).add hq1r
    have t3 : Tests (rowInput s m) (fun z =>
        if z.2.val % n z.1 - c z.1 = 0 then true
        else if z.2.val / n z.1 - (c z.1 + f z.1) < 2 * a₁ z.1 then
          decide (z.2.val % n z.1 - c z.1 < 1 + q₁ z.1)
        else decide (1 + q₁ z.1 ≤ z.2.val % n z.1 - c z.1)) :=
      (Tests.cond (hjc.equal (Counts.constant _ 0)) (Tests.fixed _ true)
        (Tests.cond (hicf.lt h2a1r) (hjc.lt h1q1) (h1q1.le hjc))).same fun z => by
        by_cases h0 : z.2.val % n z.1 - c z.1 = 0 <;> simp [h0]
    exact ((((hj.lt hi).and (hcf.le hi)).and ((hcr.le hj).and (hj.lt hcf))).and t3)
  have hpos : Writes s (fun x => encodeSign (ReverseGame.gameSigns (r x) (q₁ x) (q₂ x) (a₁ x) (a₂ x)).positive) := by
    apply (Writes.digits hnn (fun x slot =>
      let i := slot.val / n x; let j := slot.val % n x
      decide (j < i) && decide (c x + f x ≤ i) &&
        (decide (c x ≤ j) && decide (j < c x + f x)) &&
        (if j - c x = 0 then true
         else if i - (c x + f x) < 2 * a₁ x then decide (j - c x < 1 + q₁ x)
         else decide (1 + q₁ x ≤ j - c x))) hguard).eq; intro x
    unfold encodeSign encodeTable; congr 1; funext slot
    dsimp only; rcases hp : finProdFinEquiv.symm slot with ⟨ii, jj⟩
    have hii : slot.val / n x = ii.val := congrArg (fun p => p.1.val) hp
    have hjj : slot.val % n x = jj.val := congrArg (fun p => p.2.val) hp
    rw [hii, hjj]
    by_cases hlt : jj.val < ii.val
    · simp only [hlt, decide_true, Bool.true_and, dite_true, ReverseGame.gameSigns]
      by_cases h1 : c x + f x ≤ ii.val
      · simp only [h1, decide_true, Bool.true_and, dite_true, c, f]
        by_cases h2 : c x ≤ jj.val ∧ jj.val < c x + f x
        · simp only [h2.1, h2.2, decide_true, Bool.true_and, and_self, dite_true, gameGuardBool, c, f]
        · have hf2 : (decide (c x ≤ jj.val) && decide (jj.val < c x + f x)) = false := by
            by_cases ha' : c x ≤ jj.val <;> by_cases hb' : jj.val < c x + f x <;> simp [ha', hb']
            exact h2 ⟨ha', hb'⟩
          simp only [hf2, Bool.false_and, h2, dite_false, c, f]
      · simp only [h1, decide_false, Bool.false_and, dite_false, c, f]
    · simp [hlt]
  have hneg : Writes s (fun x => encodeSign (ReverseGame.gameSigns (r x) (q₁ x) (q₂ x) (a₁ x) (a₂ x)).negative) := by
    have hpre := (hj.lt hi).and ((hj.lt hcr).and (hi.lt hcf))
    apply (Writes.digits hnn (fun x slot =>
      decide (slot.val % n x < slot.val / n x) &&
        (decide (slot.val % n x < c x) && decide (slot.val / n x < c x + f x)) ||
      let i := slot.val / n x; let j := slot.val % n x
      decide (j < i) && decide (c x + f x ≤ i) &&
        (decide (c x ≤ j) && decide (j < c x + f x)) &&
        (if j - c x = 0 then true
         else if i - (c x + f x) < 2 * a₁ x then decide (j - c x < 1 + q₁ x)
         else decide (1 + q₁ x ≤ j - c x))) (hpre.or hguard)).eq; intro x
    unfold encodeSign encodeTable; congr 1; funext slot
    dsimp only; rcases hp : finProdFinEquiv.symm slot with ⟨ii, jj⟩
    have hii : slot.val / n x = ii.val := congrArg (fun p => p.1.val) hp
    have hjj : slot.val % n x = jj.val := congrArg (fun p => p.2.val) hp
    rw [hii, hjj]
    by_cases hlt : jj.val < ii.val
    · simp only [hlt, decide_true, Bool.true_and, dite_true, ReverseGame.gameSigns]
      by_cases h0 : jj.val < c x ∧ ii.val < c x + f x
      · simp [h0.1, h0.2, c, f]
      · have hp0 : (decide (jj.val < c x) && decide (ii.val < c x + f x)) = false := by
          by_cases ha' : jj.val < c x <;> by_cases hb' : ii.val < c x + f x <;> simp [ha', hb']
          exact h0 ⟨ha', hb'⟩
        simp only [hp0, Bool.false_or, h0, ite_false, c, f]
        by_cases h1 : c x + f x ≤ ii.val
        · simp only [h1, decide_true, Bool.true_and, dite_true, c, f]
          by_cases h2 : c x ≤ jj.val ∧ jj.val < c x + f x
          · simp only [h2.1, h2.2, decide_true, Bool.true_and, and_self, dite_true, gameGuardBool, c, f]
          · have hf2 : (decide (c x ≤ jj.val) && decide (jj.val < c x + f x)) = false := by
              by_cases ha' : c x ≤ jj.val <;> by_cases hb' : jj.val < c x + f x <;> simp [ha', hb']
              exact h2 ⟨ha', hb'⟩
            simp only [hf2, Bool.false_and, h2, dite_false, c, f]
        · simp only [h1, decide_false, Bool.false_and, dite_false, c, f]
    · simp [hlt]
  exact hpos.append hneg

theorem Writes.compileGameToRank {Γ : A → SuccinctTwoProverGame} {K : A → Nat}
    (hr : Counts s (fun a => (Γ a).r))
    (hq1 : Counts s (fun a => (Γ a).q₁))
    (hq2 : Counts s (fun a => (Γ a).q₂))
    (ha1 : Counts s (fun a => (Γ a).a₁))
    (ha2 : Counts s (fun a => (Γ a).a₂))
    (hf1 : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((Γ a).question₁ i))))
    (hf2 : Writes s (fun a => BitEmit.table (List.ofFn fun j => encodeCircuit ((Γ a).question₂ j))))
    (hacc : Writes s (fun a => encodeCircuit (Γ a).accept))
    (hK : Writes s (fun a => encodeNat (K a))) :
    Writes s (fun a => GlobalRankEncoding.encodeInstance (ReverseGame.compileGameToRank (Γ a) (K a))) := by
  let r := fun a => (Γ a).r; let q₁ := fun a => (Γ a).q₁; let q₂ := fun a => (Γ a).q₂
  let a₁ := fun a => (Γ a).a₁; let a₂ := fun a => (Γ a).a₂
  let c := fun a => r a + 1; let f := fun a => 1 + (q₁ a + q₂ a)
  let n := fun a => gameQueryCount (r a) (q₁ a) (q₂ a) (a₁ a) (a₂ a)
  have hc : Counts s c := hr.add (Counts.constant s 1)
  have hf : Counts s f := (Counts.constant s 1).add (hq1.add hq2)
  have h2a1 := (Counts.constant s 2).mul ha1
  have h2a2 := (Counts.constant s 2).mul ha2
  have hn : Counts s n := hc.add (hf.add (h2a1.add h2a2))
  let B0 := fun a => CircuitBody.empty (n a)
  let argQ1 : ∀ a, Fin (q₁ a) → Fin (r a) → Fin (n a + (B0 a).gateCount) :=
    fun _ _ k => ⟨k.val, by have := k.isLt; dsimp only [B0, n, r, gameQueryCount, CircuitBody.empty] at *; omega⟩
  let B1 := fun a => (B0 a).embedFamily (Γ a).question₁ (argQ1 a)
  let argQ2 : ∀ a, Fin (q₂ a) → Fin (r a) → Fin (n a + (B1 a).gateCount) :=
    fun _ _ k => ⟨k.val, by have := k.isLt; dsimp only [n, r, gameQueryCount] at *; omega⟩
  let B2 := fun a => (B1 a).embedFamily (Γ a).question₂ (argQ2 a)
  let argAcc : ∀ a, Fin (r a + a₁ a + a₂ a) → Fin (n a + (B2 a).gateCount) := fun a k =>
    ⟨if k.val < r a then k.val
     else if k.val < r a + a₁ a then c a + f a + 2 * (k.val - r a)
     else c a + f a + 2 * a₁ a + 2 * (k.val - (r a + a₁ a)),
      by have := k.isLt; dsimp only [n, c, f, r, a₁, a₂, gameQueryCount] at *; split <;> [omega; split <;> omega]⟩
  let B3 := fun a => (B2 a).embed (Γ a).accept (argAcc a)
  obtain ⟨hgc1, hqw1, hfl1⟩ := Writes.embedFamily_parts (B := B0) (sub := fun a => (Γ a).question₁)
    (arg := argQ1) (fun _ _ w => w) hn (Counts.constant s 0) hq1 (hr.row q₁) hf1
    (Counts.index (rowInput s q₁)) (fun _ _ _ => rfl)
  obtain ⟨hgc2, hqw2, hfl2⟩ := Writes.embedFamily_parts (B := B1) (sub := fun a => (Γ a).question₂)
    (arg := argQ2) (fun _ _ w => w) hn hgc1 hq2 (hr.row q₂) hf2
    (Counts.index (rowInput s q₂)) (fun _ _ _ => rfl)
  have hw := Counts.index s; have hsrc := Writes.liftIndex (Writes.input s)
  have hrI := hr.pull Prod.fst hsrc; have ha1I := ha1.pull Prod.fst hsrc
  have hcfI := (hc.add hf).pull Prod.fst hsrc; have h2a1I := h2a1.pull Prod.fst hsrc
  have hargA : Counts (indexedWord s) (fun v =>
      if v.2 < r v.1 then v.2
      else if v.2 < r v.1 + a₁ v.1 then c v.1 + f v.1 + 2 * (v.2 - r v.1)
      else c v.1 + f v.1 + 2 * a₁ v.1 + 2 * (v.2 - (r v.1 + a₁ v.1))) :=
    (Counts.ite (hw.lt hrI) hw
      (Counts.ite (hw.lt (hrI.add ha1I))
        (hcfI.add ((Counts.constant _ 2).mul (hw.sub hrI)))
        ((hcfI.add h2a1I).add ((Counts.constant _ 2).mul (hw.sub (hrI.add ha1I)))))).same fun v => by
      by_cases h1 : v.2 < (Γ v.1).r <;> simp [r, a₁, c, f, h1]
  obtain ⟨hga, haw, hfl3⟩ := Writes.embed_parts (shift := fun a => n a + (B2 a).gateCount)
    (arg := argAcc)
    (fun a w => if w < r a then w else if w < r a + a₁ a then c a + f a + 2 * (w - r a)
      else c a + f a + 2 * a₁ a + 2 * (w - (r a + a₁ a)))
    (hn.add hgc2) ((hr.add ha1).add ha2) hacc hargA (fun _ _ => rfl)
  let tot := fun a => n a + (B3 a).gateCount
  have hgc3 : Counts s (fun a => (B3 a).gateCount) := (hgc2.add hga).same fun _ => rfl
  have htot : Counts s tot := hn.add hgc3
  have h12 : ∀ a, (B1 a).gateCount ≤ (B2 a).gateCount := fun a => by
    change (B1 a).gateCount ≤ ((B1 a).embedFamilyAux _ _).val.gateCount
    rw [((B1 a).embedFamilyAux _ _).property]; omega
  have h23 : ∀ a, (B2 a).gateCount ≤ (B3 a).gateCount := fun _ => Nat.le_add_right _ _
  have h13 : ∀ a, (B1 a).gateCount ≤ (B3 a).gateCount := fun a => (h12 a).trans (h23 a)
  let p : ∀ a, UnboundedFormula (Fin (tot a)) := fun a =>
    gameOutputFormula (r a) (q₁ a) (q₂ a) (a₁ a) (a₂ a) (tot a) (Nat.le_add_right _ _)
      (fun i => ((B0 a).embedFamilyOut (Γ a).question₁ (argQ1 a) i).castLE (Nat.add_le_add_left (h13 a) _))
      (fun j => ((B1 a).embedFamilyOut (Γ a).question₂ (argQ2 a) j).castLE (Nat.add_le_add_left (h23 a) _))
      ((B2 a).embedOut (Γ a).accept (argAcc a))
  have hp : Writes s (fun a => encodeFormula (p a)) := by
    have hpz := Writes.formulaNeg (Writes.formulaInput (n := tot)
      (fun a => ⟨r a, by dsimp only [tot, n, gameQueryCount]; omega⟩) hr)
    have hao := Writes.formulaInput (n := tot)
      (fun a => ⟨c a, by dsimp only [tot, c, n, gameQueryCount]; omega⟩) hc
    have hm1 := Writes.formulaAll hq1 (n := tot)
      (fun a i => .agree (.input ⟨c a + 1 + i.val, by have := i.isLt; dsimp only [tot, c, n, q₁, gameQueryCount] at *; omega⟩)
        (.input (((B0 a).embedFamilyOut (Γ a).question₁ (argQ1 a) i).castLE (Nat.add_le_add_left (h13 a) _))))
      (Writes.formulaAgree
        (Writes.formulaInput (n := fun z : Rows q₁ => tot z.1)
          (fun z : Rows q₁ => ⟨c z.1 + 1 + z.2.val, by have := z.2.isLt; dsimp only [tot, c, n, q₁, gameQueryCount] at *; omega⟩)
          (((hc.row q₁).add (Counts.constant _ 1)).add (Counts.column s q₁)))
        (Writes.formulaInput (n := fun z : Rows q₁ => tot z.1)
          (fun z : Rows q₁ => ((B0 z.1).embedFamilyOut (Γ z.1).question₁ (argQ1 z.1) z.2).castLE (Nat.add_le_add_left (h13 z.1) _)) hqw1))
    have hm2 := Writes.formulaAll hq2 (n := tot)
      (fun a j => .agree (.input ⟨c a + 1 + q₁ a + j.val, by have := j.isLt; dsimp only [tot, c, n, q₁, q₂, gameQueryCount] at *; omega⟩)
        (.input (((B1 a).embedFamilyOut (Γ a).question₂ (argQ2 a) j).castLE (Nat.add_le_add_left (h23 a) _))))
      (Writes.formulaAgree
        (Writes.formulaInput (n := fun z : Rows q₂ => tot z.1)
          (fun z : Rows q₂ => ⟨c z.1 + 1 + q₁ z.1 + z.2.val, by have := z.2.isLt; dsimp only [tot, c, n, q₁, q₂, gameQueryCount] at *; omega⟩)
          ((((hc.row q₂).add (Counts.constant _ 1)).add (hq1.row q₂)).add (Counts.column s q₂)))
        (Writes.formulaInput (n := fun z : Rows q₂ => tot z.1)
          (fun z : Rows q₂ => ((B1 z.1).embedFamilyOut (Γ z.1).question₂ (argQ2 z.1) z.2).castLE (Nat.add_le_add_left (h23 z.1) _)) hqw2))
    have hcf := hc.add hf
    have hr1 := Writes.formulaAll ha1 (n := tot)
      (fun a i => .xor
        (.input ⟨c a + f a + 2 * i.val, by have := i.isLt; dsimp only [tot, c, f, n, a₁, gameQueryCount] at *; omega⟩)
        (.input ⟨c a + f a + 2 * i.val + 1, by have := i.isLt; dsimp only [tot, c, f, n, a₁, gameQueryCount] at *; omega⟩))
      (Writes.formulaXor
        (Writes.formulaInput (n := fun z : Rows a₁ => tot z.1)
          (fun z : Rows a₁ => ⟨c z.1 + f z.1 + 2 * z.2.val, by have := z.2.isLt; dsimp only [tot, c, f, n, a₁, gameQueryCount] at *; omega⟩)
          ((hcf.row a₁).add ((Counts.constant _ 2).mul (Counts.column s a₁))))
        (Writes.formulaInput (n := fun z : Rows a₁ => tot z.1)
          (fun z : Rows a₁ => ⟨c z.1 + f z.1 + 2 * z.2.val + 1, by have := z.2.isLt; dsimp only [tot, c, f, n, a₁, gameQueryCount] at *; omega⟩)
          (((hcf.row a₁).add ((Counts.constant _ 2).mul (Counts.column s a₁))).add (Counts.constant _ 1))))
    have hr2 := Writes.formulaAll ha2 (n := tot)
      (fun a j => .xor
        (.input ⟨c a + f a + 2 * a₁ a + 2 * j.val, by have := j.isLt; dsimp only [tot, c, f, n, a₁, a₂, gameQueryCount] at *; omega⟩)
        (.input ⟨c a + f a + 2 * a₁ a + 2 * j.val + 1, by have := j.isLt; dsimp only [tot, c, f, n, a₁, a₂, gameQueryCount] at *; omega⟩))
      (Writes.formulaXor
        (Writes.formulaInput (n := fun z : Rows a₂ => tot z.1)
          (fun z : Rows a₂ => ⟨c z.1 + f z.1 + 2 * a₁ z.1 + 2 * z.2.val, by have := z.2.isLt; dsimp only [tot, c, f, n, a₁, a₂, gameQueryCount] at *; omega⟩)
          (((hcf.row a₂).add (h2a1.row a₂)).add ((Counts.constant _ 2).mul (Counts.column s a₂))))
        (Writes.formulaInput (n := fun z : Rows a₂ => tot z.1)
          (fun z : Rows a₂ => ⟨c z.1 + f z.1 + 2 * a₁ z.1 + 2 * z.2.val + 1, by have := z.2.isLt; dsimp only [tot, c, f, n, a₁, a₂, gameQueryCount] at *; omega⟩)
          ((((hcf.row a₂).add (h2a1.row a₂)).add ((Counts.constant _ 2).mul (Counts.column s a₂))).add (Counts.constant _ 1))))
    have haw' := Writes.formulaInput (n := tot) (fun a => (B2 a).embedOut (Γ a).accept (argAcc a)) haw
    exact Writes.formulaBoth (Writes.formulaBoth hpz hao)
      (Writes.formulaBoth (Writes.formulaBoth hm1 hm2) (Writes.formulaBoth (Writes.formulaBoth hr1 hr2) haw'))
  have hcirc : Writes s (fun a => encodeCircuit (gameOutputCircuit (Γ a))) := by
    refine (((hgc3.add (Counts.constant s 1)).unary.append htot.unary).append
      (((hfl1.append hfl2).append hfl3).append hp)).eq fun a => ?_
    unfold gameOutputCircuit
    change _ = unary ((B3 a).gateCount + 1) ++ unary (tot a) ++
      encodeFields (fun i => encodeFormula (((B3 a).push (p a)).gate i))
    rw [CircuitBody.encodeFields_push,
        show encodeFields (fun i => encodeFormula ((B3 a).gate i)) =
            encodeFields (fun i => encodeFormula ((B2 a).gate i)) ++ _ from
          CircuitBody.encodeFields_embed (B2 a) (Γ a).accept (argAcc a),
        show encodeFields (fun i => encodeFormula ((B2 a).gate i)) =
            encodeFields (fun i => encodeFormula ((B1 a).gate i)) ++ _ from
          CircuitBody.encodeFields_embedFamily (B1 a) (Γ a).question₂ (argQ2 a),
        show encodeFields (fun i => encodeFormula ((B1 a).gate i)) =
            encodeFields (fun i => encodeFormula ((B0 a).gate i)) ++ _ from
          CircuitBody.encodeFields_embedFamily (B0 a) (Γ a).question₁ (argQ1 a)]
    have he0 : encodeFields (fun i => encodeFormula ((B0 a).gate i)) = [] := rfl
    simp only [he0, List.nil_append, List.append_assoc]; rfl
  exact ((hn.unary.append (Writes.gameSigns hr hq1 hq2 ha1 ha2)).append hcirc).append hK

private def dummyGame : SuccinctTwoProverGame :=
  ⟨0, 0, 0, 0, 0, Fin.elim0, Fin.elim0, BooleanCircuit.constant 0 false⟩

theorem Computes.compileGameToRankBits : Computes compileGameToRankBits := by
  apply Writes.computes
  obtain ⟨hok, hr, hq1, hq2, ha1, ha2, hf1, hf2, hacc⟩ := (Writes.input id).readGame_parts
  let Γ : List Bool → SuccinctTwoProverGame := fun w => (readGame w).getD dummyGame
  have hr' : Counts id (fun w => (Γ w).r) := hr.same fun w => by dsimp [Γ]; cases readGame w <;> rfl
  have hq1' : Counts id (fun w => (Γ w).q₁) := hq1.same fun w => by dsimp [Γ]; cases readGame w <;> rfl
  have hq2' : Counts id (fun w => (Γ w).q₂) := hq2.same fun w => by dsimp [Γ]; cases readGame w <;> rfl
  have ha1' : Counts id (fun w => (Γ w).a₁) := ha1.same fun w => by dsimp [Γ]; cases readGame w <;> rfl
  have ha2' : Counts id (fun w => (Γ w).a₂) := ha2.same fun w => by dsimp [Γ]; cases readGame w <;> rfl
  have hf1' : Writes id (fun w => BitEmit.table (List.ofFn fun i => encodeCircuit ((Γ w).question₁ i))) :=
    (Writes.branch hok hf1 (Writes.fixed id [])).eq fun w =>
      opt_getD_branch (readGame w) dummyGame (fun g => BitEmit.table (List.ofFn fun i => encodeCircuit (g.question₁ i)))
  have hf2' : Writes id (fun w => BitEmit.table (List.ofFn fun j => encodeCircuit ((Γ w).question₂ j))) :=
    (Writes.branch hok hf2 (Writes.fixed id [])).eq fun w =>
      opt_getD_branch (readGame w) dummyGame (fun g => BitEmit.table (List.ofFn fun j => encodeCircuit (g.question₂ j)))
  have hacc' : Writes id (fun w => encodeCircuit (Γ w).accept) :=
    (Writes.branch hok hacc (Writes.fixed id (encodeCircuit dummyGame.accept))).eq fun w =>
      opt_getD_branch (readGame w) dummyGame (fun g => encodeCircuit g.accept)
  have hcomp := Writes.compileGameToRank (K := fun _ => 0) hr' hq1' hq2' ha1' ha2' hf1' hf2' hacc'
    ((Writes.fixed id []).eq fun _ => encodeNat_zero_eq.symm)
  exact (Writes.branch hok hcomp (Writes.fixed id [])).eq fun w => by
    unfold ReverseGame.compileGameToRankBits
    exact opt_match_branch (readGame w) dummyGame
      (fun g => GlobalRankEncoding.encodeInstance (ReverseGame.compileGameToRank g 0))
      (fun o => match o with | some g => GlobalRankEncoding.encodeInstance (ReverseGame.compileGameToRank g 0) | none => [])
      rfl (fun _ => rfl)

theorem Computes.roundTripBits : Computes roundTripBits := by
  apply Writes.computes
  obtain ⟨hok, hq, _, _, _⟩ := (Writes.input id).readGlobalInstance_parts
  have hgraph : Writes id (fun w => ReverseGame.compileGlobalBlockGraphBits w) :=
    (Writes.input id).map Computes.compileGlobalBlockGraphBits
  have hgame : Writes id (fun w =>
      ReverseGame.compileConflictGameBits (unary (((GlobalRankEncoding.readInstance w).map GlobalRankEncoding.Instance.queries).getD 0 - 1) ++
        ReverseGame.compileGlobalBlockGraphBits w)) :=
    ((hq.sub (Counts.constant id 1)).unary.append hgraph).map Computes.compileConflictGameBits
  have hrt := hgame.map Computes.compileGameToRankBits
  refine (Writes.branch hok hrt (Writes.fixed id [])).eq fun w => ?_
  unfold ReverseGame.roundTripBits
  rcases h : GlobalRankEncoding.readInstance w with _ | I
  · simp [id_eq, h]
  · simp only [id_eq, h, Option.isSome_some, Option.map_some, Option.getD_some, ite_true]
    have hg : ReverseGame.compileGlobalBlockGraphBits w = encodeGraph (ReverseGame.compileGlobalBlockGraph I) := by
      simp [ReverseGame.compileGlobalBlockGraphBits, h]
    have hrg : readGraph (encodeGraph (ReverseGame.compileGlobalBlockGraph I)) = some (ReverseGame.compileGlobalBlockGraph I) :=
      readGraph_encode _
    rw [hg]
    simp only [ReverseGame.compileConflictGameBits, readUnary_encode, hrg,
      ReverseGame.compileGameToRankBits, readGame_encode, roundTrip]

/-- Reusable polynomial-time evaluator for `run I.system` (used in R3 and R5). -/
theorem Writes.evalRun {I : A → ActualRankEncoding.Instance}
    (hq : Counts s (fun a => (I a).queries))
    (hloc : Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((I a).localCircuit i)))) :
    Writes s (fun a => List.ofFn (run (I a).system)) := by
  have hlen (a : A) : (List.ofFn (run (I a).system)).length = (I a).queries := List.length_ofFn
  have hall : Writes s (fun a => (List.ofFn (run (I a).system)).take (I a).queries) := by
    refine Writes.boundedSteps hq hq (fun a k => (List.ofFn (run (I a).system)).take k)
      ((Writes.fixed s []).eq fun _ => rfl) ?_ (fun a k hk => by simp [hlen, hk])
    intro u src hk hpre
    let i : ∀ z : Rows (fun a => (I a).queries), Fin (I z.1).queries := fun z => z.2
    have hcirc : Writes u (fun z : Rows (fun a => (I a).queries) => encodeCircuit ((I z.1).localCircuit z.2)) :=
      (hloc.pull Sigma.fst src).lookupFn (fun z => z.2) hk
    have hpre' : Writes u (fun z : Rows (fun a => (I a).queries) =>
        List.ofFn (history (run (I z.1).system) z.2)) :=
      hpre.eq fun z => by
        apply List.ext_getElem <;> simp [Nat.le_of_lt z.2.isLt, history]
    have hbit := Tests.evalCircuit hk hcirc hpre'
    refine (hpre.append hbit).eq fun z => ?_
    have hi : z.2.val < (List.ofFn (run (I z.1).system)).length := by simp [z.2.isLt]
    rw [List.take_succ_eq_append_getElem hi]
    congr 1; simp only [List.getElem_ofFn, Fin.eta, List.cons.injEq, and_true]
    exact (Bool.eq_iff_iff.mpr (run_spec (I z.1).system z.2)).symm
  exact hall.eq fun a => List.take_of_length_le (hlen a).le

/-! ### R3: Metric reductions among exact rank, succinct `α`, total `α`, and game count -/

theorem encodeNat_double_add (a : Nat) (b : Bool) :
    encodeNat (2 * a + if b then 1 else 0) =
      if (encodeNat a).isEmpty then (if b then [true] else []) else encodeNat a ++ [b] := by
  by_cases ha : a = 0
  · subst ha; rw [encodeNat_zero_eq]; cases b <;> rfl
  · have hne : (encodeNat a).isEmpty = false := by
      cases h : encodeNat a with
      | nil =>
        have := readNat_encode a; rw [h] at this
        have h0 : readNat [] = 0 := rfl
        rw [h0] at this; exact absurd this.symm ha
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    set k := (encodeNat a).length
    have hk_eq : k = a.size := encodeNat_length a
    have hk_pos : 0 < k := by rw [hk_eq]; exact Nat.size_pos.mpr (Nat.pos_of_ne_zero ha)
    have ha_lo : 2 ^ (k - 1) ≤ a := Nat.lt_size.mp (by omega)
    have ha_hi : a < 2 ^ k := Nat.size_le.mp (by omega)
    let v := 2 * a + if b then 1 else 0
    have hv_lo : 2 ^ k ≤ v := by
      have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Nat.pow_succ']
      dsimp only [v]; cases b <;> omega
    have hv_hi : v < 2 ^ (k + 1) := by rw [Nat.pow_succ']; dsimp only [v]; cases b <;> simp <;> omega
    have hvl : (encodeNat v).length = k + 1 := by
      rw [encodeNat_length]; have h1 := Nat.lt_size.mpr hv_lo; have h2 := Nat.size_le.mpr hv_hi; omega
    have hrl : (encodeNat a ++ [b]).length = k + 1 := by simp [k]
    have hval : readNat (encodeNat a ++ [b]) = v := by
      rw [readNat_append, readNat_encode]
      have hb : readNat [b] = if b then 1 else 0 := by cases b <;> rfl
      rw [hb, List.length_singleton, Nat.pow_one]; dsimp only [v]; omega
    have hrt : ∀ l : List Bool, List.ofFn (binaryTranscript l.length (readNat l)) = l := fun l => by
      unfold readNat; rw [encode_binaryValue, List.ofFn_get]
    have e1 : List.ofFn (binaryTranscript (k + 1) v) = encodeNat v := by
      have h := hrt (encodeNat v); rwa [hvl, readNat_encode] at h
    have e2 : List.ofFn (binaryTranscript (k + 1) v) = encodeNat a ++ [b] := by
      have h := hrt (encodeNat a ++ [b]); rwa [hrl, hval] at h
    exact e1.symm.trans e2

end NPOracle.BitEmit
