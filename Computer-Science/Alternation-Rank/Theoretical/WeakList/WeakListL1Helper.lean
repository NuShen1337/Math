import Theoretical.WeakList.WeakListL1Model
import Theoretical.WeakList.WeakListAlgoSudan
import Theoretical.WeakList.WeakListCurve
import Theoretical.Hierarchy.Advice.FiniteConcentration
import Theoretical.Machines.Core.FixedBatchAdvice
import Theoretical.Hierarchy.Advice.BatchSATCertificate
import Theoretical.Hierarchy.Advice.UniformSATCertificates
import Theoretical.Hierarchy.Advice.UniformSATCheck
import Theoretical.Hierarchy.Advice.AdviceTests
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Hierarchy.Advice.OracleAmplification
import Theoretical.Machines.BitOracle.BitPowers
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Machines.BitOracle.BitTableSearch
import Theoretical.Hierarchy.H2.H2LownessReplay
import Theoretical.Hierarchy.H2.H2Closure

open scoped BigOperators

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed FiniteConcentration BatchAdvice H2Lowness H2Closure

/-! ### `Transcript` slicing and binary-to-`Fin` `BitEmit` helpers -/

theorem readPair_fst_writer {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hm : Counts s m) {t : ∀ a, Transcript (m a + n a)}
    (ht : Writes s (fun a => List.ofFn (t a))) :
    Writes s (fun a => List.ofFn (readPair (m := m a) (n := n a) (t a)).1) := by
  refine (ht.take hm).eq fun a => List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_take, List.getElem_ofFn, readPair]
  exact congrArg (t a) (Fin.ext (by simp))

theorem readPair_snd_writer {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hm : Counts s m) {t : ∀ a, Transcript (m a + n a)}
    (ht : Writes s (fun a => List.ofFn (t a))) :
    Writes s (fun a => List.ofFn (readPair (m := m a) (n := n a) (t a)).2) := by
  refine (ht.drop hm).eq fun a => List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_drop, List.getElem_ofFn, readPair]
  exact congrArg (t a) (Fin.ext (by simp [Nat.add_comm]))

theorem readTable_writer {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hn : Counts s n) {t : ∀ a, Transcript (m a * n a)}
    (ht : Writes s (fun a => List.ofFn (t a)))
    (i : ∀ a, Fin (m a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => List.ofFn (AdaptiveSATBlocks.readTable (m := m a) (n := n a) (t a) (i a))) := by
  refine ((ht.drop (Counts.mul hi hn)).take hn).eq fun a => ?_
  have hmul : (i a).val * n a + n a ≤ m a * n a := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (i a).isLt
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega) fun j hj _ => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, AdaptiveSATBlocks.readTable]
  exact congrArg (t a) (Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]))

theorem read_unary {A : Type} {s : A → List Bool} {n : A → Nat}
    (hu : Writes s (fun a => unary (n a))) : Counts s n :=
  (hu.map (stream indexOnes false)).eq fun a => by simpa using first_ones (n a) []

theorem bitsToFin_finToBits {k : Nat} (j : Fin (2 ^ k)) : bitsToFin (finToBits j) = j := by
  apply Fin.ext; dsimp only [bitsToFin, finToBits]
  have aux : ∀ (m v : Nat), (∑ i : Fin m, if v.testBit i.val then 2 ^ i.val else 0) = v % 2 ^ m := by
    intro m; induction m with
    | zero => intro v; simp [Nat.mod_one]
    | succ m ih =>
      intro v
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih v, Nat.pow_succ, Nat.mod_mul, Nat.testBit,
        Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have hm := Nat.mod_lt (v / 2 ^ m) (by decide : 0 < 2)
      interval_cases h : v / 2 ^ m % 2 <;> simp
  exact (Finset.sum_congr rfl fun i _ => rfl).trans ((aux k j.val).trans (Nat.mod_eq_of_lt j.isLt))

theorem finToBits_bitsToFin {k : Nat} (t : Transcript k) : finToBits (bitsToFin t) = t := by
  have aux : ∀ (m : Nat) (u : Transcript m) (idx : Fin m),
      (∑ i : Fin m, if u i then 2 ^ i.val else 0).testBit idx.val = u idx := by
    intro m; induction m with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      intro u idx
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      have hlt : (∑ i : Fin m, if u i.castSucc then 2 ^ i.val else 0) < 2 ^ m := (bitsToFin (fun i => u i.castSucc)).isLt
      refine Fin.lastCases ?_ ?_ idx
      · rw [Fin.val_last]
        cases h : u (Fin.last m) with
        | false => simp [Nat.testBit_lt_two_pow hlt]
        | true =>
          simp only [Fin.val_castSucc, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]; rfl
      · intro j
        rw [Fin.val_castSucc]
        simp only [Fin.val_castSucc]
        rw [← ih (fun i => u i.castSucc) j]
        cases h : u (Fin.last m) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        | true =>
          simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ m = 2 ^ (m - j.val) * 2 ^ j.val := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_right _ _ (by positivity), Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
          have hev : 2 ∣ 2 ^ (m - j.val) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := hev; rw [hq, Nat.mul_comm 2 q, Nat.add_mul_mod_self_right]
  funext i; exact aux k t i

def bitsToFinEquiv (k : Nat) : Transcript k ≃ Fin (2 ^ k) where
  toFun := bitsToFin
  invFun := finToBits
  left_inv := finToBits_bitsToFin
  right_inv := bitsToFin_finToBits

theorem bitsToFin_writer {A : Type} {s : A → List Bool} {k cap : A → Nat}
    (hk : Counts s k) (hcap : Counts s cap) (hbound : ∀ a, 2 ^ k a ≤ cap a)
    {t : ∀ a, Transcript (k a)} (ht : Writes s (fun a => List.ofFn (t a))) :
    Counts s (fun a => (bitsToFin (t a)).val) := by
  let pval (a : A) (m : Nat) : Nat :=
    ∑ i : Fin m, if (List.ofFn (t a))[i.val]?.getD false then 2 ^ i.val else 0
  have hle (a : A) (m : Nat) (hm : m ≤ k a) : pval a m ≤ cap a ∧ 2 ^ m ≤ cap a := by
    have h1 : ∀ r (f : Fin r → Bool), (∑ i : Fin r, if f i then 2 ^ i.val else 0) < 2 ^ r :=
      fun r f => (bitsToFin f).isLt
    have h2 : 2 ^ m ≤ cap a := (Nat.pow_le_pow_right (by decide) hm).trans (hbound a)
    exact ⟨(h1 m _).le.trans h2, h2⟩
  let st (a : A) (m : Nat) := frame (unary (pval a m)) (unary (2 ^ m))
  have hinit : Writes s (fun a => st a 0) :=
    ((Writes.fixed s [false]).pair (Writes.fixed s [true, false])).eq fun _ => rfl
  have hstCap : Counts s (fun a => 3 * cap a + 6) :=
    Counts.add (Counts.mul (Counts.constant s 3) hcap) (Counts.constant s 6)
  have hiter : Writes s (fun a => st a (k a)) := by
    refine Writes.boundedSteps hk hstCap st hinit ?_ fun a m hm => by
      have ⟨h1, h2⟩ := hle a m hm
      simp only [st, frame, List.length_append, unary_length]; omega
    intro u src idx cur
    obtain ⟨uAcc, uPow⟩ := read_frame (s := u) (w := fun z => unary (pval z.1 z.2.val))
      (r := fun z => unary (2 ^ z.2.val)) cur
    have hacc := read_unary uAcc
    have hpow := read_unary uPow
    have hbit := (ht.pull Sigma.fst src).bit idx
    have hnextAcc : Counts u (fun z => pval z.1 (z.2.val + 1)) := by
      refine (Writes.branch hbit (Counts.add hacc hpow) hacc).eq fun z => ?_
      change (if (List.ofFn (t z.1))[z.2.val]?.getD false = true then List.replicate (pval z.1 z.2.val + 2 ^ z.2.val) true
        else List.replicate (pval z.1 z.2.val) true) = List.replicate (pval z.1 (z.2.val + 1)) true
      dsimp only [pval]; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      cases (List.ofFn (t z.1))[z.2.val]?.getD false <;> simp
    have hnextPow : Counts u (fun z => 2 ^ (z.2.val + 1)) :=
      (Counts.mul (Counts.constant u 2) hpow).same fun z => by rw [Nat.pow_succ, Nat.mul_comm]
    exact hnextAcc.unary.pair hnextPow.unary
  refine (read_unary (read_frame (s := s) (w := fun a => unary (pval a (k a)))
    (r := fun a => unary (2 ^ k a)) hiter).1).same fun a => ?_
  dsimp only [pval, bitsToFin]
  refine Finset.sum_congr rfl fun i _ => by simp

/-! ### Check-point fixing (§A.1.3) and majority amplification -/

private theorem card_lt_sum_bad {Ω X : Type} [Fintype Ω] [Fintype X] (bad : X → Ω → Prop)
    (h : ∑ x : X, eventCount Ω (bad x) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ x : X, ¬ bad x ω := by
  classical
  have hu : eventCount Ω (fun ω => ∃ x, bad x ω) ≤ ∑ x, eventCount Ω (bad x) := by
    have hc : ∀ P : Ω → Prop, [DecidablePred P] → eventCount Ω P = (Finset.univ.filter P).card := by
      intro P _; unfold eventCount; congr 1; ext x; simp
    rw [hc (fun ω => ∃ x, bad x ω)]
    simp_rw [fun x => hc (bad x)]
    refine (Finset.card_le_card fun ω hω => ?_).trans Finset.card_biUnion_le
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hlt : (Finset.univ.filter fun ω => ∃ x, bad x ω).card < (Finset.univ : Finset Ω).card := by
    have : eventCount Ω (fun ω => ∃ x, bad x ω) = (Finset.univ.filter fun ω => ∃ x, bad x ω).card := by
      unfold eventCount; congr 1; ext x; simp
    rw [← this, Finset.card_univ]; omega
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨ω, fun x hx => hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩)⟩

/-- Check-point fixing lemma (§A.1.3): for any family of `[0, 1]`-valued success scores
`g x a` with uniform expectation `≥ 99/100` over `a ∈ A`, there exist `T = checkpointCount inputBits`
check points `a : Fin T → A` simultaneously achieving average score `≥ 9/10` on all `x ∈ X`. -/
private theorem checkpoint_fixing_core {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (inputBits T : Nat) (hT_ge : 1000 * (inputBits + 1) + 1 ≤ T)
    (hX : Fintype.card X ≤ 2 ^ inputBits)
    (g : X → A → ℝ) (h0 : ∀ x a, 0 ≤ g x a) (h1 : ∀ x a, g x a ≤ 1)
    (hmean : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (g x)) :
    ∃ a : Fin T → A, ∀ x : X, (9 / 10 : ℝ) * T ≤ ∑ i : Fin T, g x (a i) := by
  let bad (x : X) (a : Fin T → A) : Prop :=
    (9 / 100 : ℝ) * T ≤ ∑ i : Fin T, (uniformMean (g x) - g x (a i))
  have hΩ_pos : (0 : ℝ) < Fintype.card (Fin T → A) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_bound : Real.exp (-((9 / 100 : ℝ) ^ 2 * T / 4)) * (2 : ℝ) ^ inputBits < 1 := by
    have hT_r : (1000 * (inputBits + 1) + 1 : ℝ) ≤ T := by exact_mod_cast hT_ge
    have harg : (2 : ℝ) * (inputBits + 1) ≤ (9 / 100 : ℝ) ^ 2 * T / 4 := by linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (inputBits + 1) ≤ Real.exp ((9 / 100 : ℝ) ^ 2 * T / 4) := by
      calc (2 : ℝ) ^ (inputBits + 1) ≤ (Real.exp 1) ^ (inputBits + 1) :=
            pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((inputBits + 1 : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ Real.exp ((9 / 100 : ℝ) ^ 2 * T / 4) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
    have : (2 : ℝ) ^ inputBits < (2 : ℝ) ^ (inputBits + 1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) inputBits]
    linarith
  have hsum_r : (∑ x : X, (eventCount (Fin T → A) (bad x) : ℝ)) < Fintype.card (Fin T → A) := by
    calc (∑ x : X, (eventCount (Fin T → A) (bad x) : ℝ))
        ≤ ∑ _x : X, Real.exp (-((9 / 100 : ℝ) ^ 2 * T / 4)) * Fintype.card (Fin T → A) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have ht := uniform_mean_lower_tail (g x) (h0 x) (h1 x) T (9 / 100) (by norm_num) (by norm_num)
          exact (div_le_iff₀ hΩ_pos).mp ht
      _ = (Fintype.card X : ℝ) * (Real.exp (-((9 / 100 : ℝ) ^ 2 * T / 4)) * Fintype.card (Fin T → A)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ inputBits * (Real.exp (-((9 / 100 : ℝ) ^ 2 * T / 4)) * Fintype.card (Fin T → A)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by positivity)
      _ = (Real.exp (-((9 / 100 : ℝ) ^ 2 * T / 4)) * (2 : ℝ) ^ inputBits) * Fintype.card (Fin T → A) := by ring
      _ < 1 * Fintype.card (Fin T → A) := mul_lt_mul_of_pos_right hexp_bound hΩ_pos
      _ = Fintype.card (Fin T → A) := one_mul _
  have hsum_nat : ∑ x : X, eventCount (Fin T → A) (bad x) < Fintype.card (Fin T → A) := by
    rw [← Nat.cast_sum] at hsum_r; exact Nat.cast_lt.mp hsum_r
  obtain ⟨a, ha⟩ := card_lt_sum_bad bad hsum_nat
  refine ⟨a, fun x => ?_⟩
  have hnb : ∑ i : Fin T, (uniformMean (g x) - g x (a i)) < (9 / 100 : ℝ) * T := not_le.mp (ha x)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnb
  have hm := hmean x
  nlinarith

theorem checkpoint_fixing {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (inputBits : Nat) (hX : Fintype.card X ≤ 2 ^ inputBits)
    (g : X → A → ℝ) (h0 : ∀ x a, 0 ≤ g x a) (h1 : ∀ x a, g x a ≤ 1)
    (hmean : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (g x)) :
    let T := checkpointCount inputBits
    ∃ a : Fin T → A, ∀ x : X, (9 / 10 : ℝ) * T ≤ ∑ i : Fin T, g x (a i) :=
  checkpoint_fixing_core inputBits (checkpointCount inputBits) (Nat.le_pow_clog (by decide) _) hX g h0 h1 hmean

/-- Majority amplification for `majorityOpt`: if a single trial outputs `some v` with
failure probability at most `1/3`, then `majorityReps H` independent trials fail to
return `some v` with probability at most `1 / (100 * (H + 1))`. -/
private theorem majorityOpt_amplify_core {Ω β : Type} [Fintype Ω] (eq : β → β → Bool)
    (heq : ∀ u v, eq u v = true ↔ u = v) (p : Ω → Option β) (v : β)
    (herr : 3 * eventCount Ω (fun ω => p ω ≠ some v) ≤ Fintype.card Ω) (H k m : Nat)
    (hkm_eq : k = 6 * m) (hm_ge : 100 * (H + 1) ≤ 2 ^ m) :
    100 * (H + 1) * eventCount (Fin (2 * k) → Ω) (fun tapes => majorityOpt eq (fun i => p (tapes i)) ≠ some v) ≤
      Fintype.card (Fin (2 * k) → Ω) := by
  classical
  let bad (ω : Ω) : Prop := p ω ≠ some v
  have hdet : ∀ tapes : Fin (2 * k) → Ω, repetitionErrors bad tapes < k →
      majorityOpt eq (fun i => p (tapes i)) = some v := by
    intro tapes hlt
    let xs (i : Fin (2 * k)) := p (tapes i)
    let cnt (w : β) := (List.ofFn fun j : Fin (2 * k) =>
      match xs j with | none => false | some u => eq u w).count true
    have hcnt_eq : ∀ w : β, cnt w = (Finset.univ.filter fun j : Fin (2 * k) => xs j = some w).card := by
      intro w
      dsimp only [cnt]
      rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map,
        List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
        List.toFinset_filter]
      congr 1; ext j
      cases hx : xs j <;> simp [Function.comp, heq, hx]
    have hcv : k < cnt v := by
      rw [hcnt_eq]
      have hrep : repetitionErrors bad tapes = (Finset.univ.filter fun j : Fin (2 * k) => xs j ≠ some v).card := by
        unfold repetitionErrors; rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : bad (tapes j) <;> simp [indicator, h, bad, xs]
      have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
        (p := fun j => xs j = some v)
      have hsame_f : (Finset.univ.filter fun j : Fin (2 * k) => xs j ≠ some v) =
          (Finset.univ.filter fun j : Fin (2 * k) => ¬ xs j = some v) := by
        ext j; simp [ne_eq]
      rw [hsame_f] at hrep
      rw [Finset.card_univ, Fintype.card_fin] at hcompl; omega
    have hother : ∀ w : β, w ≠ v → ¬ (2 * k < 2 * cnt w) := by
      intro w hne hbig
      rw [hcnt_eq] at hbig hcv
      classical
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * k) => xs j = some v)
          (Finset.univ.filter fun j : Fin (2 * k) => xs j = some w) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (Option.some.inj (h2.symm.trans h1))
      have hsum := (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_univ _
      rw [Fintype.card_fin] at hsum; omega
    have hpos_v : 0 < (Finset.univ.filter fun j : Fin (2 * k) => xs j = some v).card := by
      have : k < (Finset.univ.filter fun j : Fin (2 * k) => xs j = some v).card := by rwa [← hcnt_eq]
      exact Nat.lt_of_le_of_lt (Nat.zero_le k) this
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos_v
    have hxs0 : xs i0 = some v := (Finset.mem_filter.mp hi0).2
    let pred (i : Fin (2 * k)) : Bool := match xs i with | none => false | some w => decide (2 * k < 2 * cnt w)
    have hp0 : pred i0 = true := by simp [pred, hxs0]; omega
    have hfind : ∀ (m : Nat) (q : Fin m → Bool), (∃ i, q i = true) →
        ∃ h : findFirst q < m, q ⟨findFirst q, h⟩ = true := by
      intro m; induction m with
      | zero => rintro _ ⟨i, _⟩; exact Fin.elim0 i
      | succ m ih =>
        intro q ⟨i, hi⟩
        unfold findFirst; rw [List.finRange_succ, List.find?_cons]
        cases h0 : q 0 with
        | true => exact ⟨Nat.zero_lt_succ _, by simpa using h0⟩
        | false =>
          have hex : ∃ j : Fin m, q j.succ = true := by
            refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
            rw [h0] at *; intro h; cases h
          obtain ⟨hs, hqs⟩ := ih (fun j => q j.succ) hex
          unfold findFirst at hs hqs
          simp only [List.find?_map, show (q ∘ Fin.succ) = (fun j : Fin m => q j.succ) from rfl]
          have hff : ∀ (o : Option (Fin m)) (h1 : Option.elim o m Fin.val < m),
              q (Fin.succ ⟨Option.elim o m Fin.val, h1⟩) = true →
              ∃ h2 : Option.elim (o.map Fin.succ) (m + 1) Fin.val < m + 1,
                q ⟨Option.elim (o.map Fin.succ) (m + 1) Fin.val, h2⟩ = true := by
            intro o; cases o with
            | none => intro h1; exact (Nat.lt_irrefl m h1).elim
            | some j => intro _ hqj; exact ⟨Nat.succ_lt_succ j.isLt, hqj⟩
          exact hff _ hs hqs
    obtain ⟨hf, hpf⟩ := hfind (2 * k) pred ⟨i0, hp0⟩
    have hdite : ∀ {m : Nat} {a b : Nat} {f : (i : Nat) → i < m → Option β}, a = b →
        (if h : a < m then f a h else none) = (if h : b < m then f b h else none) := by
      rintro _ _ _ _ rfl; rfl
    unfold majorityOpt; dsimp only
    refine (hdite (f := fun i hi => p (tapes ⟨i, hi⟩)) (b := findFirst pred) (congrArg findFirst (funext fun i => by
      dsimp only [pred, cnt, xs]; cases p (tapes i)
      · rfl
      · exact congrArg (fun c => decide (2 * k < 2 * c))
          (congrArg (List.count true) (congrArg List.ofFn (funext fun j => by cases p (tapes j) <;> rfl)))))).trans ?_
    rw [dite_eq_left hf]
    dsimp only [pred, xs] at hpf
    cases hx : p (tapes ⟨findFirst pred, hf⟩) with
    | none => rw [hx] at hpf; cases hpf
    | some w =>
      by_cases hwv : w = v
      · exact congrArg some hwv
      · rw [hx] at hpf; exact (hother w hwv (of_decide_eq_true hpf)).elim
  have hmono : eventCount (Fin (2 * k) → Ω) (fun tapes => majorityOpt eq (fun i => p (tapes i)) ≠ some v) ≤
      eventCount (Fin (2 * k) → Ω) (fun tapes => k ≤ repetitionErrors bad tapes) :=
    eventCount_mono fun t ht => not_lt.mp fun hlt => ht (hdet t hlt)
  have himf := independent_majority_failure bad k herr
  have hpow : (8 / 9 : ℝ) ^ k ≤ 1 / (100 * (H + 1) : ℝ) := by
    have h89 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
    have hkm : (8 / 9 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m := by
      rw [hkm_eq, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h89 m
    have hhm_r : (100 * (H + 1) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm_ge
    calc (8 / 9 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m := hkm
      _ = 1 / (2 : ℝ) ^ m := by rw [one_div_pow]
      _ ≤ 1 / (100 * (H + 1) : ℝ) := one_div_le_one_div_of_le (by positivity) hhm_r
  have hcr : (100 * (H + 1) : ℝ) *
      eventCount (Fin (2 * k) → Ω) (fun tapes => majorityOpt eq (fun i => p (tapes i)) ≠ some v) ≤
      (Fintype.card Ω : ℝ) ^ (2 * k) := by
    have hm' : (eventCount (Fin (2 * k) → Ω) (fun tapes => majorityOpt eq (fun i => p (tapes i)) ≠ some v) : ℝ) ≤
        (8 / 9 : ℝ) ^ k * (Fintype.card Ω : ℝ) ^ (2 * k) := (Nat.cast_le.mpr hmono).trans himf
    have hmul : (100 * (H + 1) : ℝ) * (1 / (100 * (H + 1) : ℝ)) = 1 := by
      have : (0 : ℝ) < 100 * (H + 1) := by positivity
      field_simp [this.ne']
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)) (2 * k),
      mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 100 * (H + 1))]
  have hcard : Fintype.card (Fin (2 * k) → Ω) = Fintype.card Ω ^ (2 * k) := by simp
  rw [hcard]; exact_mod_cast hcr

theorem majorityOpt_amplify {Ω β : Type} [Fintype Ω] (eq : β → β → Bool)
    (heq : ∀ u v, eq u v = true ↔ u = v) (p : Ω → Option β) (v : β)
    (herr : 3 * eventCount Ω (fun ω => p ω ≠ some v) ≤ Fintype.card Ω) (H : Nat) :
    let M := majorityReps H
    100 * (H + 1) * eventCount (Fin M → Ω) (fun tapes => majorityOpt eq (fun i => p (tapes i)) ≠ some v) ≤
      Fintype.card (Fin M → Ω) :=
  majorityOpt_amplify_core eq heq p v herr H (majorityHalf H) (Nat.clog 2 (100 * (H + 1) + 1) + 2) rfl
    ((Nat.le_succ _).trans ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 2))))

/-- Feigenbaum–Fortnow two-sided `NP/poly ∩ coNP/poly` theorem (§A.1.4): any advised
single-batch SAT-oracle reduction with input-independent SAT-YES marginals and accuracy
`≥ 99/100` above `cut` yields a `TwoSidedAdvice` verifier for `L`. -/
theorem feigenbaum_fortnow_two_sided_advice {L : List Bool → Prop} (S : AdvisedSingleBatch L) :
    TwoSidedAdvice L := by
  let q (n : Nat) := S.slots.eval n + 1
  let c (n : Nat) := S.coins.eval n
  let w (n : Nat) := S.queryCap.eval n
  let t (n : Nat) := adviceTapeCount n (q n)
  let small := 2 ^ S.cut
  let askP (n : Nat) (x : Transcript n) (a : Transcript (S.advLen.eval n))
      (r : Transcript (c n)) (j : Fin (q n)) : List Bool :=
    if hj : j.val < S.slots.eval n then S.ask n x a r ⟨j.val, hj⟩ else []
  let outP (n : Nat) (x : Transcript n) (a : Transcript (S.advLen.eval n))
      (r : Transcript (c n)) (ans : Transcript (q n)) : Bool :=
    S.decide n x a r (fun j => ans ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
  let d (n : Nat) := small + (S.advLen.eval n + (t n * c n + (t n * q n + 1)))
  let k (n : Nat) := t n * q n + t n * q n * w n
  let test (n : Nat) (x : Transcript n) (row : Transcript (d n)) (guess : Bool) (ev : Transcript (k n)) : Bool :=
    let p1 := readPair (m := small) row
    let p2 := readPair (m := S.advLen.eval n) p1.2
    let p3 := readPair (m := t n * c n) p2.2
    let e1 := readPair (m := t n * q n) ev
    if hlt : n < S.cut then
      let idx : Fin small := ⟨(bitsToFin x).val, (bitsToFin x).isLt.trans (Nat.pow_lt_pow_right (by decide) hlt)⟩
      guess == p1.1 idx
    else
      let tapes : Fin (t n) → Transcript (c n) := fun i => readTable p3.1 i
      let thresh : Nat := (Finset.univ.filter fun u : Fin (t n * q n + 1) => p3.2 u = true).card
      let mask : Fin (t n) → Transcript (q n) := fun i j => e1.1 (finProdFinEquiv (i, j))
      let assign : Fin (t n) → Fin (q n) → Transcript (w n) := fun i j => readTable e1.2 (finProdFinEquiv (i, j))
      checkSATCertificates (fun i j => paddedCircuit (w n) (askP n x p2.1 (tapes i) j))
        (fun i ans => outP n x p2.1 (tapes i) ans) thresh guess mask assign
  refine advice_of_tests test ?_ ?_ ?_
  · intro X s n hn
    have hq : Counts s (fun z => q (n z)) := Counts.add (Counts.eval hn S.slots) (Counts.constant s 1)
    have hc : Counts s (fun z => c (n z)) := Counts.eval hn S.coins
    have hw : Counts s (fun z => w (n z)) := Counts.eval hn S.queryCap
    have ha : Counts s (fun z => S.advLen.eval (n z)) := Counts.eval hn S.advLen
    have ht : Counts s (fun z => t (n z)) :=
      (Counts.mul (Counts.mul (Counts.constant s 4800) (Counts.add hn (Counts.constant s 1)))
        (Counts.mul hq hq)).same fun _ => by simp [t, adviceTapeCount, sq]
    have htq := Counts.mul ht hq
    exact ⟨Counts.add (Counts.constant s small) (Counts.add ha (Counts.add (Counts.mul ht hc) (Counts.add htq (Counts.constant s 1)))),
      Counts.add htq (Counts.mul htq hw)⟩
  · intro X s n x row guess ev hn hx hrow hguess hev
    have hq : Counts s (fun z => q (n z)) := Counts.add (Counts.eval hn S.slots) (Counts.constant s 1)
    have hc : Counts s (fun z => c (n z)) := Counts.eval hn S.coins
    have hw : Counts s (fun z => w (n z)) := Counts.eval hn S.queryCap
    have ha : Counts s (fun z => S.advLen.eval (n z)) := Counts.eval hn S.advLen
    have ht : Counts s (fun z => t (n z)) :=
      (Counts.mul (Counts.mul (Counts.constant s 4800) (Counts.add hn (Counts.constant s 1)))
        (Counts.mul hq hq)).same fun _ => by simp [t, adviceTapeCount, sq]
    have htq := Counts.mul ht hq
    have hsm := readPair_fst_writer (Counts.constant s small) hrow
    have hp12 := readPair_snd_writer (Counts.constant s small) hrow
    have hadv := readPair_fst_writer ha hp12
    have hp22 := readPair_snd_writer ha hp12
    have htapes := readPair_fst_writer (Counts.mul ht hc) hp22
    have hthrBits := readPair_snd_writer (Counts.mul ht hc) hp22
    have hmask := readPair_fst_writer htq hev
    have hassign := readPair_snd_writer (Counts.mul ht hq) hev
    have hthresh : Counts s (fun z => (Finset.univ.filter fun u : Fin (t (n z) * q (n z) + 1) =>
        (readPair (m := t (n z) * c (n z)) (readPair (m := S.advLen.eval (n z))
          (readPair (m := small) (row z)).2).2).2 u = true).card) := by
      refine (Counts.bits (Counts.add htq (Counts.constant s 1))
        (fun z u => (readPair (m := t (n z) * c (n z)) (readPair (m := S.advLen.eval (n z))
          (readPair (m := small) (row z)).2).2).2 u)
        (Tests.digit (hthrBits.row (fun z => t (n z) * q (n z) + 1)) (fun z => z.2) (Counts.column s _))).same fun z => ?_
      rw [countBits, List.sum_ofFn, Finset.card_filter]
    have hcert : Tests s (fun z => checkSATCertificates
        (fun i j => paddedCircuit (w (n z)) (askP (n z) (x z) (readPair (m := S.advLen.eval (n z)) (readPair (m := small) (row z)).2).1
          (AdaptiveSATBlocks.readTable (readPair (m := t (n z) * c (n z)) (readPair (m := S.advLen.eval (n z)) (readPair (m := small) (row z)).2).2).1 i) j))
        (fun i ans => outP (n z) (x z) (readPair (m := S.advLen.eval (n z)) (readPair (m := small) (row z)).2).1
          (AdaptiveSATBlocks.readTable (readPair (m := t (n z) * c (n z)) (readPair (m := S.advLen.eval (n z)) (readPair (m := small) (row z)).2).2).1 i) ans)
        (Finset.univ.filter fun u : Fin (t (n z) * q (n z) + 1) =>
          (readPair (m := t (n z) * c (n z)) (readPair (m := S.advLen.eval (n z))
            (readPair (m := small) (row z)).2).2).2 u = true).card
        (guess z)
        (fun i j => (readPair (m := t (n z) * q (n z)) (ev z)).1 (finProdFinEquiv (i, j)))
        (fun i j => AdaptiveSATBlocks.readTable (readPair (m := t (n z) * q (n z)) (ev z)).2 (finProdFinEquiv (i, j)))) := by
      refine certificates_writer ht hq hthresh hguess _ _ _ _ ?_ ?_ ?_
      · refine (Tests.digit (hmask.row (fun z => t (n z) * q (n z))) (fun z => z.2) (Counts.column s _)).same fun z => ?_
        exact congrArg (readPair (m := t (n z.1) * q (n z.1)) (ev z.1)).1 (finProdFinEquiv.apply_symm_apply z.2).symm
      · let r := fun z : X => t (n z) * q (n z)
        have hidx := Counts.column s r
        have hi := Counts.div hidx (Counts.row hq r)
        have hj := Counts.mod hidx (Counts.row hq r)
        have htapeI := readTable_writer (Counts.row hc r) (htapes.row r)
          (fun z => (finProdFinEquiv.symm z.2).1) (hi.same fun z => by simp [finProdFinEquiv])
        have hslot := Counts.row (Counts.eval hn S.slots) r
        have hjv : Counts (rowInput s r) (fun z => (finProdFinEquiv.symm z.2).2.val) :=
          hj.same fun z => by simp [finProdFinEquiv]
        have hask : Writes (rowInput s r) (fun z =>
            askP (n z.1) (x z.1) (readPair (m := S.advLen.eval (n z.1)) (readPair (m := small) (row z.1)).2).1
              (AdaptiveSATBlocks.readTable (readPair (m := t (n z.1) * c (n z.1)) (readPair (m := S.advLen.eval (n z.1))
                (readPair (m := small) (row z.1)).2).2).1 (finProdFinEquiv.symm z.2).1)
              (finProdFinEquiv.symm z.2).2) := by
          refine Writes.decideCases (Counts.lt hjv hslot) ?_ ?_
          · have hju : Counts (fun u : {z : Rows r // (finProdFinEquiv.symm z.2).2.val < S.slots.eval (n z.1)} => rowInput s r u.1)
                (fun u => (finProdFinEquiv.symm u.1.2).2.val) := Writes.reindex hjv Subtype.val
            let advF (u : {z : Rows r // (finProdFinEquiv.symm z.2).2.val < S.slots.eval (n z.1)}) :=
              (readPair (m := S.advLen.eval (n u.1.1)) (readPair (m := small) (row u.1.1)).2).1
            let tapeF (u : {z : Rows r // (finProdFinEquiv.symm z.2).2.val < S.slots.eval (n z.1)}) :=
              AdaptiveSATBlocks.readTable (readPair (m := t (n u.1.1) * c (n u.1.1))
                (readPair (m := S.advLen.eval (n u.1.1)) (readPair (m := small) (row u.1.1)).2).2).1
                (finProdFinEquiv.symm u.1.2).1
            exact (S.askClocked.pull (fun u => ⟨n u.1.1, x u.1.1, advF u, tapeF u, ⟨(finProdFinEquiv.symm u.1.2).2.val, u.2⟩⟩)
              ((Writes.reindex (hx.row r) Subtype.val).pair
                ((Writes.reindex (hadv.row r) Subtype.val).pair
                  ((Writes.reindex htapeI Subtype.val).pair hju.unary)))).eq fun u => by
              dsimp only [askP, advF, tapeF]; rw [dite_eq_left u.2]
          · exact (Writes.fixed _ []).eq fun u => by dsimp only [askP]; rw [dite_eq_right u.2]
        have hasgn := readTable_writer (Counts.row hw r) (hassign.row r) (fun z => z.2) hidx
        refine (SATPorts.padded_writer hask
          (fun z => AdaptiveSATBlocks.readTable (readPair (m := t (n z.1) * q (n z.1)) (ev z.1)).2 z.2)
          hasgn fun z => by
            dsimp only [askP]; split_ifs
            · exact S.askLen _ _ _ _ _
            · exact Nat.zero_le _).same fun z => ?_
        dsimp only; rw [finProdFinEquiv.apply_symm_apply z.2]
      · let r := fun z : X => t (n z)
        have htapeI := readTable_writer (Counts.row hc r) (htapes.row r) (fun z => z.2) (Counts.column s r)
        have hans := readTable_writer (Counts.row hq r) (hmask.row r) (fun z => z.2) (Counts.column s r)
        have hansS := hans.take (Counts.row (Counts.eval hn S.slots) r)
        have hansS' : Writes (rowInput s r) (fun z => List.ofFn fun j : Fin (S.slots.eval (n z.1)) =>
            (readPair (m := t (n z.1) * q (n z.1)) (ev z.1)).1 (finProdFinEquiv (z.2, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) :=
          hansS.eq fun z => List.ext_getElem (by simp only [List.length_take, List.length_ofFn, q]; omega) fun j hj _ => by
            simp only [List.getElem_take, List.getElem_ofFn, AdaptiveSATBlocks.readTable]
        exact S.decideClocked.pull (fun z : Rows r => ⟨n z.1, x z.1, _, _, _⟩)
          ((hx.row r).pair ((hadv.row r).pair (htapeI.pair hansS')))
    let U := {z : X // n z < S.cut}
    have hsmTest : Tests (fun z : U => s z.1) (fun z =>
        guess z.1 == (readPair (m := small) (row z.1)).1
          ⟨(bitsToFin (x z.1)).val, (bitsToFin (x z.1)).isLt.trans (Nat.pow_lt_pow_right (by decide) z.2)⟩) := by
      have hidx := bitsToFin_writer (Writes.reindex hn (Subtype.val : U → X))
        (Counts.constant _ small) (fun z => Nat.pow_le_pow_right (by decide) (le_of_lt z.2))
        (Writes.reindex hx (Subtype.val : U → X))
      have hbit := Tests.digit (f := fun z : U => (readPair (m := small) (row z.1)).1)
        (Writes.reindex hsm (Subtype.val : U → X))
        (fun z => ⟨(bitsToFin (x z.1)).val, (bitsToFin (x z.1)).isLt.trans (Nat.pow_lt_pow_right (by decide) z.2)⟩) hidx
      have hgu : Tests (fun z : U => s z.1) (fun z => guess z.1) := Writes.reindex hguess Subtype.val
      exact hgu.beq hbit
    refine Writes.decideCases (Counts.lt hn (Counts.constant s S.cut)) ?_ ?_
    · exact hsmTest.same fun z => by dsimp only [test]; rw [dite_eq_left z.2]
    · have hcU : Tests (fun z : {z : X // ¬ n z < S.cut} => s z.1) _ := Writes.reindex hcert Subtype.val
      exact hcU.same fun z => by dsimp only [test]; rw [dite_eq_right z.2]
  · intro n
    by_cases hlt : n < S.cut
    · let sm : Transcript small := fun i =>
        if hi : i.val < 2 ^ n then BitOracleTime.characteristic L (List.ofFn (finToBits ⟨i.val, hi⟩)) else false
      obtain ⟨row, hrow1, _⟩ : ∃ row : Transcript (d n), (readPair (m := small) row).1 = sm ∧ True := by
        obtain ⟨r, hr⟩ := pair_onto_bits small _ (sm, fun _ => false)
        exact ⟨r, congrArg Prod.fst hr, trivial⟩
      refine ⟨row, fun x b => ?_⟩
      constructor
      · rintro ⟨_, hev⟩
        dsimp only [test] at hev
        rw [dite_eq_left hlt, hrow1] at hev
        dsimp only [sm] at hev
        rw [dite_eq_left (bitsToFin x).isLt] at hev
        simpa [finToBits_bitsToFin] using hev
      · intro hb
        refine ⟨fun _ => false, ?_⟩
        dsimp only [test]; rw [dite_eq_left hlt, hrow1]; dsimp only [sm]
        rw [dite_eq_left (bitsToFin x).isLt, show (⟨(bitsToFin x).val, (bitsToFin x).isLt⟩ : Fin (2 ^ n)) = bitsToFin x from rfl,
          finToBits_bitsToFin, hb, beq_self_eq_true]
    · have hge : S.cut ≤ n := Nat.le_of_not_lt hlt
      have hsat_eq : ∀ (x : Transcript n) (r : Transcript (c n)) (j : Fin (q n)),
          circuitSATBit (paddedCircuit (w n) (askP n x (S.adv n) r j)) = answerBit (askP n x (S.adv n) r j) := by
        intro x r j; refine padded_circuit_sat_bit _ _ ?_
        dsimp only [askP]; split_ifs
        · exact S.askLen _ _ _ _ _
        · exact Nat.zero_le _
      obtain ⟨tapes, thresh, hcert⟩ := fixed_batch_sat_certificate n (q n) (Nat.succ_pos _)
        (by simp [Fintype.card_pi])
        (fun x : Transcript n => BitOracleTime.characteristic L (List.ofFn x))
        (fun x r j => paddedCircuit (w n) (askP n x (S.adv n) r j))
        (fun x r ans => outP n x (S.adv n) r ans)
        (fun x y j => by
          simp_rw [hsat_eq]
          dsimp only [askP]; split_ifs with hj
          · exact S.marginal n hge x y ⟨j.val, hj⟩
          · rfl)
        (fun x => by
          have := S.accurate n hge x
          convert this using 2; ext r; unfold boundedScore outP; simp_rw [hsat_eq]
          congr 1; congr 1; congr 1; funext j; dsimp only [askP]; rw [dite_eq_left j.isLt])
      have hthr_le : thresh ≤ t n * q n := by
        obtain ⟨mask, asgn, ha⟩ := (hcert (fun _ => false) (BitOracleTime.characteristic L _)).mpr rfl
        have := (check_sat_certificate_iff _ _ _ _ _).mp ⟨asgn, ha⟩
        have hle_m : ∀ {a b : Nat} (m : Fin a → Fin b → Bool), BatchAdvice.yesCount m ≤ a * b := by
          intro a b m; classical
          rw [BatchAdvice.yesCount, eventCount]
          exact (Finset.card_le_univ _).trans_eq (by simp only [Fintype.card_prod, Fintype.card_fin])
        exact this.2.1.trans (hle_m mask)
      obtain ⟨tapesB, htapesB⟩ := table_onto_bits (t n) (c n) tapes
      let thrB : Transcript (t n * q n + 1) := fun u => decide (u.val < thresh)
      obtain ⟨p3, hp3⟩ := pair_onto_bits (t n * c n) (t n * q n + 1) (tapesB, thrB)
      obtain ⟨p2, hp2⟩ := pair_onto_bits (S.advLen.eval n) _ (S.adv n, p3)
      obtain ⟨row, hrow⟩ := pair_onto_bits small _ (fun _ => false, p2)
      have hthr_card : (Finset.univ.filter fun u : Fin (t n * q n + 1) => thrB u = true).card = thresh := by
        have : (Finset.univ.filter fun u : Fin (t n * q n + 1) => u.val < thresh).card = thresh := by
          rw [show (Finset.univ.filter fun u : Fin (t n * q n + 1) => u.val < thresh) =
              (Finset.univ : Finset (Fin thresh)).image (fun u => ⟨u.val, by omega⟩) from by
            ext u; simp; constructor
            · intro hu; exact ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
            · rintro ⟨v, rfl⟩; exact v.isLt,
            Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Fin.mk.inj h), Finset.card_univ, Fintype.card_fin]
        simpa [thrB] using this
      refine ⟨row, fun x b => ?_⟩
      rw [← hcert x b]
      have htest_eq : ∀ ev, test n x row b ev =
          checkSATCertificates (fun i j => paddedCircuit (w n) (askP n x (S.adv n) (tapes i) j))
            (fun i ans => outP n x (S.adv n) (tapes i) ans) thresh b
            (fun i j => (readPair (m := t n * q n) ev).1 (finProdFinEquiv (i, j)))
            (fun i j => AdaptiveSATBlocks.readTable (readPair (m := t n * q n) ev).2 (finProdFinEquiv (i, j))) := by
        intro ev; dsimp only [test]; rw [dite_eq_right hlt]
        have htb : ∀ i, AdaptiveSATBlocks.readTable tapesB i = tapes i := fun i => congrFun htapesB i
        have hr1 : (readPair (m := S.advLen.eval n) (readPair (m := small) row).2).1 = S.adv n := by rw [hrow]; exact congrArg Prod.fst hp2
        have hr2 : (readPair (m := t n * c n) (readPair (m := S.advLen.eval n) (readPair (m := small) row).2).2).1 = tapesB := by
          rw [hrow, show (fun _ : Fin small => false, p2).2 = p2 from rfl, hp2]; exact congrArg Prod.fst hp3
        have hr3 : (readPair (m := t n * c n) (readPair (m := S.advLen.eval n) (readPair (m := small) row).2).2).2 = thrB := by
          rw [hrow, show (fun _ : Fin small => false, p2).2 = p2 from rfl, hp2]; exact congrArg Prod.snd hp3
        simp only [hr1, hr2, hr3, hthr_card, htb]; convert rfl
      constructor
      · rintro ⟨ev, hev⟩; rw [htest_eq] at hev; exact ⟨_, _, hev⟩
      · rintro ⟨mask, assign, hma⟩
        let maskB : Transcript (t n * q n) := fun u => mask (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
        obtain ⟨asgnB, hasgnB⟩ := table_onto_bits (t n * q n) (w n)
          (fun u => assign (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)
        obtain ⟨ev, hev⟩ := pair_onto_bits (t n * q n) (t n * q n * w n) (maskB, asgnB)
        refine ⟨ev, ?_⟩
        have hmask' : (fun i j => (readPair (m := t n * q n) ev).1 (finProdFinEquiv (i, j))) = mask := by
          rw [hev]; exact funext fun i => funext fun j => by dsimp only [maskB]; rw [Equiv.symm_apply_apply]
        have hasgn' : (fun i j => AdaptiveSATBlocks.readTable (readPair (m := t n * q n) ev).2 (finProdFinEquiv (i, j))) = assign := by
          rw [hev]; exact funext fun i => funext fun j => by
            dsimp only; rw [congrFun hasgnB (finProdFinEquiv (i, j)), Equiv.symm_apply_apply]
        rw [htest_eq, hmask', hasgn']; exact hma

/-- Distinct nonzero abscissas `binAbscissas h J` embedded into `Residue modulus`. -/
theorem binAbscissas_inj_nz {h J : Nat} (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] (hJ : J + 1 ≤ 2 ^ h) :
    Function.Injective (fun j : Fin J => quotientValue modulus (binAbscissas h J j)) ∧
      ∀ j : Fin J, quotientValue modulus (binAbscissas h J j) ≠ 0 := by
  have htest : ∀ a b : Nat, a < 2 ^ h → b < 2 ^ h →
      (∀ i : Fin h, a.testBit i.val = b.testBit i.val) → a = b := by
    intro a b ha hb hall
    apply Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < h
    · exact hall ⟨i, hi⟩
    · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))),
          Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]
  obtain ⟨e, _, hmap, _⟩ := quotient_coordinates_exist modulus
  have hq_inj : Function.Injective (quotientValue modulus) := fun x y hxy =>
    e.injective ((hmap x).trans (hxy.trans (hmap y).symm))
  constructor
  · intro i j hij
    have hcoeff := hq_inj hij
    have hvec := (vectorCode h).symm.injective hcoeff
    have heq := htest (i.val + 1) (j.val + 1) (by omega) (by omega) fun k => by
      simpa [lowEntry, binAbscissas] using congrFun hvec k
    exact Fin.ext (by omega)
  · intro j hj
    rw [← quotient_zero modulus] at hj
    have hcoeff := hq_inj hj
    have h0 : (vectorCode h) (fun _ : Fin h => (0 : ZMod 2)) = fun _ => false := by
      funext k; rfl
    have hvec := congrFun (congrArg (vectorCode h) hcoeff)
    have heq := htest (j.val + 1) 0 (by omega) (Nat.two_pow_pos h) fun k => by
      have hk := hvec k
      simp only [binAbscissas, lowEntry, Equiv.apply_symm_apply, h0] at hk
      simpa using hk
    omega

/-- `eventCount` is invariant under equivalences. -/
theorem eventCount_congr_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) :
    eventCount α (fun a => P (e a)) = eventCount β P := by
  classical
  rw [eventCount, eventCount]
  refine Finset.card_bij (fun a _ => e a) (fun a ha => ?_) (fun _ _ _ _ h => e.injective h) (fun b hb => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · exact ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩

/-- `eventCount` of a predicate depending only on the first factor of `α ≃ β × γ`. -/
theorem eventCount_fst_equiv {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (P : β → Prop) :
    eventCount α (fun a => P (e a).1) = eventCount β P * Fintype.card γ := by
  classical
  rw [eventCount_congr_equiv e (fun p => P p.1), eventCount, eventCount]
  have h : (Finset.univ.filter fun p : β × γ => P p.1) = (Finset.univ.filter P) ×ˢ (Finset.univ : Finset γ) := by
    ext ⟨b, c⟩; simp
  rw [h, Finset.card_product, Finset.card_univ]

/-- `eventCount` splits as a sum over a second coordinate (used to fix auxiliary coins). -/
theorem eventCount_prod_sum {α β : Type} [Fintype α] [Fintype β] (P : α → β → Prop) :
    eventCount (α × β) (fun p => P p.1 p.2) = ∑ b : β, eventCount α (fun a => P a b) := by
  classical
  simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Splitting `Transcript (m + n)` into `Transcript m × Transcript n` via `readPair`. -/
noncomputable def readPairEquiv (m n : Nat) : Transcript (m + n) ≃ Transcript m × Transcript n :=
  Equiv.ofBijective (readPair (m := m) (n := n)) ⟨by
    intro x y h
    funext i
    by_cases hi : i.val < m
    · exact congrFun (congrArg Prod.fst h) ⟨i.val, hi⟩
    · have h2 := congrFun (congrArg Prod.snd h) ⟨i.val - m, by omega⟩
      simpa [readPair, show m + (i.val - m) = i.val by omega] using h2,
    pair_onto_bits m n⟩

/-- Splitting `Transcript (m * n)` into `Fin m → Transcript n` via `AdaptiveSATBlocks.readTable`. -/
noncomputable def readTableEquiv (m n : Nat) : Transcript (m * n) ≃ (Fin m → Transcript n) :=
  Equiv.ofBijective (AdaptiveSATBlocks.readTable (m := m) (n := n)) ⟨by
    intro x y h
    funext i
    have h2 := congrFun (congrFun h (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
    dsimp only [AdaptiveSATBlocks.readTable] at h2
    rwa [finProdFinEquiv.apply_symm_apply] at h2,
    table_onto_bits m n⟩

/-- Prefix-suffix splitting of `Fin M → α` for `m ≤ M`. -/
def finPrefixEquiv {α : Type} {m M : Nat} (hle : m ≤ M) :
    (Fin M → α) ≃ (Fin m → α) × (Fin (M - m) → α) where
  toFun f := (fun i => f ⟨i.val, i.isLt.trans_le hle⟩, fun j => f ⟨m + j.val, by have := j.isLt; omega⟩)
  invFun p k := if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m, by have := k.isLt; omega⟩
  left_inv f := funext fun k => by
    by_cases hk : k.val < m
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]; exact congrArg f (Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hk)))
  right_inv p := Prod.ext
    (funext fun i => by simp only [i.isLt, ↓reduceDIte])
    (funext fun j => by
      have h : ¬ (m + j.val < m) := Nat.not_lt.mpr (Nat.le_add_right m j.val)
      simp only [h, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left m j.val)))

/-- `Fin.elim` removing a single coordinate `i₀ : Fin m` from `Fin m → α`. -/
def piSplitAt {α : Type} {m : Nat} (i₀ : Fin m) :
    (Fin m → α) ≃ α × ({i : Fin m // i ≠ i₀} → α) where
  toFun f := (f i₀, fun j => f j.1)
  invFun p i := if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
  left_inv f := funext fun i => by by_cases hi : i = i₀ <;> simp [hi]
  right_inv p := Prod.ext (by simp) (funext fun j => by simp [j.2])

/-- `encField (transcriptToCoeff h t) = List.ofFn t`. -/
theorem encField_transcriptToCoeff {h : Nat} (t : Transcript h) :
    encField (transcriptToCoeff h t) = List.ofFn t := by
  change List.ofFn (vectorCode h ((vectorCode h).symm t)) = List.ofFn t
  rw [Equiv.apply_symm_apply]

/-- `transcriptToFieldVec s h` is a bijection `Transcript (s * h) ≃ (Fin s → Coefficients h)`. -/
noncomputable def transcriptToFieldVecEquiv (s h : Nat) :
    Transcript (s * h) ≃ (Fin s → Coefficients h) :=
  (readTableEquiv s h).trans (Equiv.piCongrRight fun _ => (vectorCode h).symm)

/-- Union bound for `eventCount` over a finite index type `Fin H`. -/
theorem eventCount_exists_fin_le {Ω : Type} [Fintype Ω] {H : Nat} (P : Fin H → Ω → Prop) :
    eventCount Ω (fun ω => ∃ i : Fin H, P i ω) ≤ ∑ i : Fin H, eventCount Ω (P i) := by
  have hc : ∀ (Q : Ω → Prop) [DecidablePred Q], eventCount Ω Q = (Finset.univ.filter Q).card := by
    intro Q _; unfold eventCount; congr 1; ext ω; simp
  classical
  rw [hc (fun ω => ∃ i : Fin H, P i ω)]
  simp_rw [fun i => hc (P i)]
  refine (Finset.card_le_card fun ω hω => ?_).trans Finset.card_biUnion_le
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hi⟩⟩

/-- `Nat.clog 2 u ≤ u` for all `u`. -/
theorem clog_two_le (u : Nat) : Nat.clog 2 u ≤ u := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact (Nat.lt_two_pow_self).le

/-- `2 ^ Nat.clog 2 u ≤ 2 * u` for all `u ≥ 1`. -/
theorem two_pow_clog_le {u : Nat} (hu : 1 ≤ u) : 2 ^ Nat.clog 2 u ≤ 2 * u := by
  cases h : Nat.clog 2 u with
  | zero => simp; omega
  | succ k =>
    have hlt : k < Nat.clog 2 u := by omega
    have hp : 2 ^ k < u := (Nat.lt_clog_iff_pow_lt (by decide)).mp hlt
    rw [Nat.pow_succ, Nat.mul_comm]; omega

/-- `transcriptToCoeff h` is bijective, with inverse `coeffToTranscript h`. -/
def coeffEquiv (h : Nat) : Transcript h ≃ Coefficients h := (vectorCode h).symm

/-- Unpacking a fixed-width `m`-element table using `readTable` on a `Nat` slice `Transcript (M * n)` with `m ≤ M`. -/
theorem take_prefix_transcript {m M : Nat} (hle : m ≤ M) (t : Transcript M) :
    (List.ofFn t).take m = List.ofFn fun i : Fin m => t ⟨i.val, i.isLt.trans_le hle⟩ := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => by simp

/-- `encField` injective via `vectorCode`. -/
theorem encField_eq_iff {h : Nat} (a b : Coefficients h) :
    decide (coeffs a = coeffs b) = true ↔ a = b := by
  rw [decide_eq_true_eq]
  constructor
  · intro hab; apply (vectorCode h).injective
    funext i
    have hi := congrArg (fun l : List Bool => l[i.val]?) hab
    change (List.ofFn (vectorCode h a))[i.val]? = (List.ofFn (vectorCode h b))[i.val]? at hi
    simpa using hi
  · rintro rfl; rfl

end NPOracle.WeakList
