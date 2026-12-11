import Theoretical.WeakList.WeakListL3Model
import Theoretical.WeakList.WeakListL2
import Theoretical.Hierarchy.Advice.UniformParityCheck
import Theoretical.Hierarchy.Advice.UniformParityTimedCheck
import Theoretical.Hierarchy.Field.ConstructedResidueChecker
import Theoretical.Hierarchy.Field.ResidueRound
import Theoretical.Hierarchy.H2.H2LownessSelfRed
import Theoretical.Hierarchy.H2.H2LownessReplay
import Theoretical.Hierarchy.H2.H2Closure
import Theoretical.Hierarchy.Toda.TodaSATPorts

open scoped BigOperators

namespace NPOracle.WeakList

open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
  SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed BatchAdvice BitOracleTime BitQuerySubstitution
  RawParityWitnessVerifierTM LocalArithmetization BinarySumCheckField
  BitOracleCount RandomCutSampling H2Lowness H2Closure

/-! ### Part 1: Slot-dependent parallel sum-check soundness (§A.4.2) -/

private theorem uniformCheck_bit_eq (n : Nat) (b : Bool) :
    quotientValue (UniformCheck.modulus n) (encodedBit (UniformCheck.bits n) b) = bit b := by
  have h : 0 < UniformCheck.bits n := width_pos _ _
  cases b
  · exact quotient_zero _
  · exact quotient_one h _

private theorem uniformCheck_claim_iff (w : List Bool) (b : Bool)
    [Fact (Irreducible (monicCandidate _ (UniformCheck.modulus w.length)))] :
    quotientValue (UniformCheck.modulus w.length) (encodedBit (UniformCheck.bits w.length) b) =
      SumCheck.partialSum (traceValue (parityConstraints w.length))
        ((UniformCheck.history w).map (quotientValue (UniformCheck.modulus w.length))) (parityTailWidth w.length) ↔
    b = wordCircuitParity w := by
  have : CharP (Residue (UniformCheck.modulus w.length)) 2 :=
    ((AdjoinRoot.of (monicCandidate _ (UniformCheck.modulus w.length))).charP_iff_charP 2).mp inferInstance
  have target := fixed_topology_parity_extension (F := Residue (UniformCheck.modulus w.length)) w
  rw [List.ofFn_get] at target
  change SumCheck.partialSum (traceValue (parityConstraints w.length))
    (w.map (bit (R := Residue (UniformCheck.modulus w.length)))) (parityTailWidth w.length) = _ at target
  simp only [UniformCheck.history, List.map_map, Function.comp_def, uniformCheck_bit_eq, target]
  cases b <;> cases wordCircuitParity w <;> simp [bit]

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth degreeBound

/-- **Per-branch sum-check soundness (`§A.4.2`)**: For any fixed word `w`, any wrong
claim `b ≠ wordCircuitParity w`, and ANY slot-indexed answer oracle
`replyAt : Fin (UniformCheck.slots w.length) → List Bool → Bool` (so distinct slots
may use distinct independent pinned-curve decoder coins!), `UniformCheck.post` accepts
on at most `1/4` of all sum-check random tapes. -/
theorem l3_branch_soundness (w : List Bool)
    (replyAt : Fin (UniformCheck.slots w.length) → List Bool → Bool)
    (b : Bool) (hwrong : b ≠ wordCircuitParity w) :
    4 * eventCount (Transcript (UniformCheck.coins w.length))
      (fun tape => UniformCheck.post w tape b (fun slot => replyAt slot (UniformCheck.query w tape slot)) = true) ≤
      Fintype.card (Transcript (UniformCheck.coins w.length)) := by
  classical
  let n := w.length
  let r := parityTailWidth n
  let cs := parityConstraints n
  let h := UniformCheck.bits n
  let mod := UniformCheck.modulus n
  let nodes := UniformCheck.nodes n
  have : Fact (Irreducible (monicCandidate h mod)) := ⟨(UniformCheck.field n).2⟩
  have hclaim_wrong : quotientValue mod (encodedBit h b) ≠
      SumCheck.partialSum (traceValue cs) ((UniformCheck.history w).map (quotientValue mod)) r :=
    mt (uniformCheck_claim_iff w b).mp hwrong
  let provide (pref : List (Coefficients h)) (rem : Nat) (j : Fin (degreeBound cs + 1)) : Coefficients h :=
    if hrem : rem < r then
      let i : Fin r := ⟨r - (rem + 1), by omega⟩
      (vectorCode h).symm fun k : Fin h =>
        replyAt (finProdFinEquiv (finProdFinEquiv (i, j), k))
          (rawResidueQuery rem mod k cs (pref ++ [nodes j]))
    else fun _ => 0
  have hpost_eq (tape : Transcript (UniformCheck.coins n)) :
      UniformCheck.post w tape b (fun slot => replyAt slot (UniformCheck.query w tape slot)) =
        passesSamples mod cs nodes provide (UniformCheck.history w) (UniformCheck.tapeEquiv n tape) (encodedBit h b) := by
    unfold UniformCheck.post
    have hmsg : Rounds.answer (fun i j k =>
          replyAt (finProdFinEquiv (finProdFinEquiv (i, j), k))
            (UniformCheck.query w tape (finProdFinEquiv (finProdFinEquiv (i, j), k)))) =
        Rounds.messages provide (UniformCheck.history w) (UniformCheck.tapeEquiv n tape) := by
      funext i j
      dsimp only [Rounds.answer, Rounds.messages, provide]
      have hrem : r - (i.val + 1) < r := by have hiLt : i.val < r := i.isLt; omega
      rw [dite_eq_left hrem]
      have hi : (⟨r - (r - (i.val + 1) + 1), by have hiLt : i.val < r := i.isLt; omega⟩ : Fin r) = i :=
        Fin.ext (by dsimp only; have hiLt : i.val < r := i.isLt; omega)
      rw [hi]
      congr 1; funext k
      simp only [UniformCheck.query, Equiv.symm_apply_apply]; rfl
    rw [hmsg]
    exact Rounds.verify_eq mod cs nodes provide (UniformCheck.history w) (UniformCheck.tapeEquiv n tape) (encodedBit h b)
  obtain ⟨e, _, hmap, _⟩ := quotient_coordinates_exist mod
  have : Fintype (Residue mod) := Fintype.ofEquiv (Coefficients h) e
  have hdecode (x : Coefficients h) : e.symm (quotientValue mod x) = x := by rw [← hmap, Equiv.symm_apply_apply]
  let packTape : (Fin r → Coefficients h) ≃ (Fin r → Residue mod) := Equiv.piCongrRight fun _ => e
  let prover := sampleProver mod cs nodes provide e.symm ((UniformCheck.history w).length + r)
  let check (tp : Fin r → Residue mod) := SumCheck.passes (traceValue cs) prover (degreeBound cs)
    ((UniformCheck.history w).map (quotientValue mod)) tp (quotientValue mod (encodedBit h b))
  have hmodel (tp : Fin r → Coefficients h) :
      passesSamples mod cs nodes provide (UniformCheck.history w) tp (encodedBit h b) = check (packTape tp) := by
    rw [passes_samples_eq (width_pos r (degreeBound cs)) mod cs nodes provide e.symm hdecode]
    congr 1; funext i; exact (hmap _).symm
  have hsound := arithmetized_sum_check_sound cs ((UniformCheck.history w).map (quotientValue mod))
    r prover (quotientValue mod (encodedBit h b)) hclaim_wrong
  have hcardF : Fintype.card (Residue mod) = 2 ^ h := by rw [← Fintype.card_congr e]; simp [h]
  have hsize := enough_elements r (degreeBound cs)
  rw [card_carrier] at hsize
  have hle4 : 4 * r * degreeBound cs ≤ Fintype.card (Residue mod) := by
    unfold target at hsize
    rw [hcardF, show h = width r (degreeBound cs) from rfl]
    omega
  have hFpos : (0 : ℝ) < Fintype.card (Residue mod) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : (∑ tp : Fin r → Residue mod, uniformPrior _ tp *
      ((indicator (check tp = true) 1 : Nat) : ℝ)) ≤ 1 / 4 :=
    hsound.trans ((div_le_iff₀ hFpos).mpr (by
      have hc : (4 : ℝ) * r * degreeBound cs ≤ Fintype.card (Residue mod) := by exact_mod_cast hle4
      linarith only [hc]))
  have hsum_eq : (∑ tp : Fin r → Residue mod, uniformPrior _ tp *
      ((indicator (check tp = true) 1 : Nat) : ℝ)) =
      (eventCount (Fin r → Residue mod) (fun tp => check tp = true) : ℝ) /
        Fintype.card (Fin r → Residue mod) := by
    unfold uniformPrior eventCount
    rw [← Finset.mul_sum, inv_mul_eq_div, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    congr 1
  rw [hsum_eq, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hsum_le
  have hnatF : 4 * eventCount (Fin r → Residue mod) (fun tp => check tp = true) ≤
      Fintype.card (Fin r → Residue mod) := by
    exact_mod_cast (by linarith :
      (4 : ℝ) * (eventCount (Fin r → Residue mod) (fun tp => check tp = true) : ℝ) ≤
        (Fintype.card (Fin r → Residue mod) : ℝ))
  let eAll := (UniformCheck.tapeEquiv n).trans packTape
  have hsame : eventCount (Transcript (UniformCheck.coins n))
      (fun tape => UniformCheck.post w tape b (fun slot => replyAt slot (UniformCheck.query w tape slot)) = true) =
      eventCount (Fin r → Residue mod) (fun tp => check tp = true) := by
    rw [← eventCount_congr_equiv eAll]
    exact congrArg (eventCount _) (funext fun tape => propext (by
      simp only [eAll, Equiv.trans_apply, ← hmodel, ← hpost_eq]))
  rw [hsame, Fintype.card_congr eAll]; exact hnatF

/-- `K`-fold parallel amplification of `l3_branch_soundness`: `K` independent
sum-check copies all accept a wrong claim with probability at most `4^{-K}`. -/
theorem l3_parallel_soundness (w : List Bool) (K : Nat)
    (replyAt : Fin K → Fin (UniformCheck.slots w.length) → List Bool → Bool)
    (b : Bool) (hwrong : b ≠ wordCircuitParity w) :
    4 ^ K * eventCount (Fin K → Transcript (UniformCheck.coins w.length))
      (fun tapes => ∀ c : Fin K, UniformCheck.post w (tapes c) b
        (fun slot => replyAt c slot (UniformCheck.query w (tapes c) slot)) = true) ≤
      Fintype.card (Fin K → Transcript (UniformCheck.coins w.length)) := by
  induction K with
  | zero => simp [eventCount]
  | succ K ih =>
    let eS : (Fin (K + 1) → Transcript (UniformCheck.coins w.length)) ≃
        Transcript (UniformCheck.coins w.length) × (Fin K → Transcript (UniformCheck.coins w.length)) :=
      { toFun := fun ts => (ts 0, fun c => ts c.succ)
        invFun := fun p c => Fin.cases p.1 p.2 c
        left_inv := fun ts => funext fun c => Fin.cases rfl (fun _ => rfl) c
        right_inv := fun ⟨_, _⟩ => rfl }
    let PAll (ts : Fin (K + 1) → Transcript (UniformCheck.coins w.length)) : Prop :=
      ∀ c : Fin (K + 1), UniformCheck.post w (ts c) b
        (fun slot => replyAt c slot (UniformCheck.query w (ts c) slot)) = true
    let P0 (t0 : Transcript (UniformCheck.coins w.length)) : Prop :=
      UniformCheck.post w t0 b (fun slot => replyAt 0 slot (UniformCheck.query w t0 slot)) = true
    let PS (ts : Fin K → Transcript (UniformCheck.coins w.length)) : Prop :=
      ∀ c : Fin K, UniformCheck.post w (ts c) b
        (fun slot => replyAt c.succ slot (UniformCheck.query w (ts c) slot)) = true
    have hcnt : eventCount (Fin (K + 1) → Transcript (UniformCheck.coins w.length)) PAll =
        eventCount (Transcript (UniformCheck.coins w.length)) P0 *
        eventCount (Fin K → Transcript (UniformCheck.coins w.length)) PS := by
      classical
      rw [show eventCount (Fin (K + 1) → Transcript (UniformCheck.coins w.length)) PAll =
          eventCount (Transcript (UniformCheck.coins w.length) × (Fin K → Transcript (UniformCheck.coins w.length)))
            (fun p => P0 p.1 ∧ PS p.2) from by
        rw [← eventCount_congr_equiv eS]
        refine congrArg (eventCount _) (funext fun ts => propext ?_)
        constructor
        · intro hall; exact ⟨hall 0, fun c => hall c.succ⟩
        · rintro ⟨h0, hs⟩ c; exact Fin.cases h0 hs c]
      simp only [eventCount]
      rw [← Finset.card_product]
      congr 1; ext ⟨t0, ts⟩; simp
    change 4 ^ (K + 1) * eventCount (Fin (K + 1) → Transcript (UniformCheck.coins w.length)) PAll ≤ _
    rw [hcnt, Fintype.card_congr eS, Fintype.card_prod, pow_succ',
      show 4 * 4 ^ K * (eventCount _ P0 * eventCount _ PS) = (4 * eventCount _ P0) * (4 ^ K * eventCount _ PS) by ring]
    exact Nat.mul_le_mul (l3_branch_soundness w (replyAt 0) b hwrong) (ih (fun c => replyAt c.succ))

private theorem l3_copies_bound_gen (S H J0 W D mv : Nat)
    (hm_pow : J0 * (S * H + 1) + 1 ≤ 2 ^ mv)
    (hWD : W / D ≤ J0 * (S * (mv + 10) * H + 1)) :
    20 * (W / D) < 4 ^ (mv + 10) := by
  have h1 : mv + 11 ≤ 2 ^ (mv + 10) := Nat.lt_two_pow_self (n := mv + 10)
  have h2pos : 1 ≤ 2 ^ (mv + 10) := Nat.two_pow_pos (mv + 10)
  have hK_pow : 20 * (mv + 11) < 2 ^ (mv + 10) * 1024 := by
    have : 20 * (mv + 11) ≤ 20 * 2 ^ (mv + 10) := Nat.mul_le_mul_left 20 h1
    omega
  have h4m : (4 : Nat) ^ mv = 2 ^ mv * 2 ^ mv := by rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  have h410 : (4 : Nat) ^ 10 = 2 ^ 10 * 2 ^ 10 := by rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  have h210 : (2 : Nat) ^ 10 = 1024 := by norm_num
  have h4K : 4 ^ (mv + 10) = 2 ^ mv * (2 ^ (mv + 10) * 1024) := by
    rw [Nat.pow_add 4 mv 10, h4m, h410, Nat.pow_add 2 mv 10, h210]; ring
  have hH_le : S * (mv + 10) * H + 1 ≤ (S * H + 1) * (mv + 11) := by
    have : (S * H + 1) * (mv + 11) = S * (mv + 10) * H + S * H + (mv + 10) + 1 := by ring
    omega
  have hJ_le : J0 * (S * (mv + 10) * H + 1) ≤ (J0 * (S * H + 1) + 1) * (mv + 11) := by
    calc J0 * (S * (mv + 10) * H + 1) ≤ J0 * ((S * H + 1) * (mv + 11)) := Nat.mul_le_mul_left J0 hH_le
      _ = J0 * (S * H + 1) * (mv + 11) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (J0 * (S * H + 1) + 1) * (mv + 11) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [h4K]
  calc 20 * (W / D)
      ≤ 20 * (J0 * (S * (mv + 10) * H + 1)) := Nat.mul_le_mul_left 20 hWD
    _ ≤ 20 * ((J0 * (S * H + 1) + 1) * (mv + 11)) := Nat.mul_le_mul_left 20 hJ_le
    _ = (J0 * (S * H + 1) + 1) * (20 * (mv + 11)) := by ring
    _ ≤ 2 ^ mv * (20 * (mv + 11)) := Nat.mul_le_mul_right _ hm_pow
    _ < 2 ^ mv * (2 ^ (mv + 10) * 1024) := Nat.mul_lt_mul_of_pos_left hK_pow (Nat.two_pow_pos mv)

/-- Choice of `K = l3Copies` ensures `20 * (W_L3 / D) < 4^K`, keeping the union bound
over all `≤ W_L3 / D` check-point candidates strictly below `1/20`. -/
theorem l3_copies_bound (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) :
    20 * (l3W deg targets listSize rhoInv n N / sudanD (deg N)) <
      4 ^ l3Copies deg targets listSize rhoInv n N :=
  l3_copies_bound_gen (UniformCheck.slots n) (targets N)
    (sudanJ (listSize N) (sudanD (deg N)) (rhoInv N))
    (l3W deg targets listSize rhoInv n N) (sudanD (deg N))
    (Nat.clog 2 (sudanJ (listSize N) (sudanD (deg N)) (rhoInv N) * (UniformCheck.slots n * targets N + 1) + 1))
    (Nat.le_pow_clog (by decide) _)
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))

/-! ### Part 2: Decoupled L3 shared-checkpoint completeness core -/

private abbrev L3BaseC (s h J tCZ cA : Nat) :=
  (Fin s → Coefficients h) × (Fin s → Coefficients h) ×
    (Fin J → Transcript cA) × (Fin tCZ → Coefficients h)

private abbrev L3TgtC (s h J tCZ cA : Nat) :=
  Coefficients h × (Fin s → Coefficients h) ×
    (Fin J → Transcript cA) × (Fin tCZ → Coefficients h)

private abbrev L3Omega (s h J tCZ cA H' : Nat) :=
  (Fin s → Coefficients h) × L3BaseC s h J tCZ cA × (Fin H' → L3TgtC s h J tCZ cA)

private local instance instFintypeL3BaseC (s h J tCZ cA : Nat) : Fintype (L3BaseC s h J tCZ cA) :=
  @instFintypeProd _ _ (inferInstance : Fintype (Fin s → Coefficients h))
    (@instFintypeProd _ _ (inferInstance : Fintype (Fin s → Coefficients h))
      (@instFintypeProd _ _ (inferInstance : Fintype (Fin J → Transcript cA))
        (inferInstance : Fintype (Fin tCZ → Coefficients h))))

private local instance instFintypeL3TgtC (s h J tCZ cA : Nat) : Fintype (L3TgtC s h J tCZ cA) :=
  @instFintypeProd _ _ (inferInstance : Fintype (Coefficients h))
    (@instFintypeProd _ _ (inferInstance : Fintype (Fin s → Coefficients h))
      (@instFintypeProd _ _ (inferInstance : Fintype (Fin J → Transcript cA))
        (inferInstance : Fintype (Fin tCZ → Coefficients h))))

private local instance instFintypeL3Omega (s h J tCZ cA H' : Nat) : Fintype (L3Omega s h J tCZ cA H') :=
  @instFintypeProd _ _ (inferInstance : Fintype (Fin s → Coefficients h))
    (@instFintypeProd _ _ (instFintypeL3BaseC s h J tCZ cA)
      (@Pi.instFintype _ _ _ _ fun _ => instFintypeL3TgtC s h J tCZ cA))

private abbrev L3BaseF (s : Nat) (F : Type) (J tCZ cA : Nat) :=
  (((Fin s → F) × (Fin s → F)) × (Fin J → Transcript cA)) × (Fin tCZ → F)

private abbrev L3TgtF (s : Nat) (F : Type) (J tCZ cA : Nat) :=
  (F × (Fin s → F)) × ((Fin J → Transcript cA) × (Fin tCZ → F))

private theorem l3_completeness_core {s h B J D W tCZ cA H' ρInv : Nat}
    (hh : 0 < h) (hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv * (H' + 1) ≤ J) (hW : W = sudanW J ρInv)
    (hQ : 100000 * J * (H' + 1) ≤ 2 ^ h - 1)
    (htCZ : czRounds ((H' + 1) * (D + 1) * (W / D) ^ 2) ≤ tCZ)
    (modulus : Coefficients h) (hirr : Irreducible (monicCandidate h modulus))
    (Z : MvPolynomial (Fin s) (Residue modulus)) (hZ : 2 * Z.totalDegree ≤ D)
    (A_raw : (Fin s → Coefficients h) → Transcript cA → Fin B → Option (Coefficients h))
    (hhit : Fintype.card ((Fin s → Coefficients h) × Transcript cA) ≤
      ρInv * eventCount ((Fin s → Coefficients h) × Transcript cA) (fun p =>
        ∃ b : Fin B, (A_raw p.1 p.2 b).map (quotientValue modulus) =
          some (MvPolynomial.eval (fun i => quotientValue modulus (p.1 i)) Z)))
    (ys : Fin H' → Fin s → Coefficients h) :
    20 * eventCount (L3Omega s h J tCZ cA H') (fun ω => ¬ (∃ zIdx : Fin (W / D), ∃ z : Coefficients h,
      curveDecodeValues (RingOps.ofBinary h modulus) (D := D) (W := W) h (binAbscissas h J)
        (fun j => A_raw (quadCurve (RingOps.ofBinary h modulus) ω.1 ω.2.1.1 ω.2.1.2.1
          (binAbscissas h J j)) (ω.2.1.2.2.1 j)) ω.2.1.2.2.2 zIdx = some z ∧
      ∀ m : Fin H', (localDecoder (RingOps.ofBinary h modulus) (D := D) (W := W) h (binAbscissas h J)
        (fun j => A_raw (pinnedCurveWithZero (RingOps.ofBinary h modulus) (ys m) ω.1
          (ω.2.2 m).2.1 (ω.2.2 m).1 (binAbscissas h J j)) ((ω.2.2 m).2.2.1 j))
        (ω.2.2 m).2.2.2 (ω.2.2 m).1 z).map (quotientValue modulus) =
          some (MvPolynomial.eval (fun i => quotientValue modulus (ys m i)) Z))) ≤
      Fintype.card (L3Omega s h J tCZ cA H') := by
  classical
  have : Fact (Irreducible (monicCandidate h modulus)) := ⟨hirr⟩
  let F := Residue modulus
  obtain ⟨e, _, hmap, _⟩ := quotient_coordinates_exist modulus
  have : Fintype F := Fintype.ofEquiv (Coefficients h) e
  have : CharP F 2 := residue_charP modulus
  have hcardF : Fintype.card F = 2 ^ h := by rw [← Fintype.card_congr e]; simp
  have hhom := hom_ofBinary hh modulus
  let eVec : (Fin s → Coefficients h) ≃ (Fin s → F) := Equiv.piCongrRight fun _ => e
  let ePts : (Fin tCZ → Coefficients h) ≃ (Fin tCZ → F) := Equiv.piCongrRight fun _ => e
  let A_F (u : Fin s → F) (r : Transcript cA) (b : Fin B) : Option F := (A_raw (eVec.symm u) r b).map e
  have hhit_F : Fintype.card ((Fin s → F) × Transcript cA) ≤
      ρInv * eventCount ((Fin s → F) × Transcript cA) (fun p => ListHits (A_F p.1 p.2) (MvPolynomial.eval p.1 Z)) := by
    let eDom := Equiv.prodCongr eVec (Equiv.refl (Transcript cA))
    rw [← Fintype.card_congr eDom, ← eventCount_congr_equiv eDom]
    refine hhit.trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
    rintro ⟨u, r⟩ ⟨b, hb⟩; refine ⟨b, ?_⟩
    dsimp only [A_F, eDom]
    rw [show (eVec.prodCongr (Equiv.refl _) (u, r)).1 = eVec u from rfl,
      show (eVec.prodCongr (Equiv.refl _) (u, r)).2 = r from rfl, eVec.symm_apply_apply]
    have hval : eVec u = fun i => quotientValue modulus (u i) := funext fun i => hmap (u i)
    rw [hval]; cases ha : A_raw u r b with
    | none => rw [ha] at hb; cases hb
    | some c => rw [ha] at hb; simp only [Option.map_some, Option.some.injEq] at hb ⊢; exact (hmap c).trans hb
  have hJ_base : sudanJ B D ρInv ≤ J := (Nat.le_mul_of_pos_right _ (Nat.succ_pos H')).trans hJ
  have ⟨hm_lt, hW_le⟩ := sudan_params_valid hD hρ hJ_base
  have hJ1 : J + 1 ≤ 2 ^ h := by
    have hp := Nat.two_pow_pos h
    have h1 : J ≤ 100000 * J * (H' + 1) :=
      (Nat.le_mul_of_pos_left J (by decide : 0 < 100000)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos H'))
    omega
  obtain ⟨hpts_inj, hpts_nz⟩ := binAbscissas_inj_nz modulus (J := J) hJ1
  subst hW
  have hsc := sharedCheckpoint_error_bound (t := tCZ) hD hh hcardF hm_lt ρInv hρ hW_le Z hZ A_F hhit_F
    (fun j => quotientValue modulus (binAbscissas h J j)) hpts_inj hpts_nz (fun m => eVec (ys m))
  have hlt20 := sudan_l3_error_lt (Q := 2 ^ h) hD hρ hJ hQ htCZ
  rw [hcardF] at hsc; push_cast at hsc hlt20
  have hprob : prob _ < 1 / 20 := hsc.trans_lt hlt20
  let ΩF := (Fin s → F) × L3BaseF s F J tCZ cA × (Fin H' → L3TgtF s F J tCZ cA)
  let BadF (ω : ΩF) : Prop := ¬ (ListHits (curveDecodeValues (RingOps.ofField F) (D := D) (W := sudanW J ρInv) h
      (fun j => quotientValue modulus (binAbscissas h J j))
      (fun j => A_F (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2
        (quotientValue modulus (binAbscissas h J j))) (ω.2.1.1.2 j)) ω.2.1.2)
      (MvPolynomial.eval ω.1 Z) ∧
    ∀ m : Fin H', localDecoder (RingOps.ofField F) (D := D) (W := sudanW J ρInv) h
      (fun j => quotientValue modulus (binAbscissas h J j))
      (fun j => A_F (pinnedCurveWithZero (RingOps.ofField F) (eVec (ys m)) ω.1 (ω.2.2 m).1.2 (ω.2.2 m).1.1
        (quotientValue modulus (binAbscissas h J j))) ((ω.2.2 m).2.1 j))
      (ω.2.2 m).2.2 (ω.2.2 m).1.1 (MvPolynomial.eval ω.1 Z) =
      some (MvPolynomial.eval (eVec (ys m)) Z))
  let eΩ : L3Omega s h J tCZ cA H' ≃ ΩF :=
    { toFun := fun ⟨a, ⟨u, v, rA, rCZ⟩, tc⟩ =>
        (eVec a, (((eVec u, eVec v), rA), ePts rCZ),
          fun m => ((e (tc m).1, eVec (tc m).2.1), ((tc m).2.2.1, ePts (tc m).2.2.2)))
      invFun := fun ⟨a, ⟨⟨⟨u, v⟩, rA⟩, rCZ⟩, tc⟩ =>
        (eVec.symm a, (eVec.symm u, eVec.symm v, rA, ePts.symm rCZ),
          fun m => (e.symm (tc m).1.1, eVec.symm (tc m).1.2, (tc m).2.1, ePts.symm (tc m).2.2))
      left_inv := fun ⟨_, ⟨_, _, _, _⟩, _⟩ => by simp
      right_inv := fun ⟨_, ⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => by simp }
  change prob BadF < 1 / 20 at hprob
  unfold prob at hprob
  rw [div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hprob
  have hnatF : 20 * eventCount ΩF BadF ≤ Fintype.card ΩF := by
    exact_mod_cast (by linarith : (20 : ℝ) * (eventCount ΩF BadF : ℝ) ≤ (Fintype.card ΩF : ℝ))
  rw [Fintype.card_congr eΩ]
  refine (Nat.mul_le_mul_left 20 ?_).trans hnatF
  rw [← eventCount_congr_equiv eΩ BadF]
  refine eventCount_mono fun ω hbad hgood => hbad ?_
  obtain ⟨⟨zIdx, hzF⟩, hallF⟩ := hgood
  have hcd_eq : (curveDecodeValues (RingOps.ofBinary h modulus) (D := D) (W := sudanW J ρInv) h (binAbscissas h J)
        (fun j => A_raw (quadCurve (RingOps.ofBinary h modulus) ω.1 ω.2.1.1 ω.2.1.2.1
          (binAbscissas h J j)) (ω.2.1.2.2.1 j)) ω.2.1.2.2.2 zIdx).map (quotientValue modulus) =
      some (MvPolynomial.eval (eVec ω.1) Z) := by
    rw [hhom.curveDecodeValues_eq]
    have hpts_eq : quotientValue modulus ∘ binAbscissas h J = fun j => quotientValue modulus (binAbscissas h J j) := rfl
    have hrcz_eq : quotientValue modulus ∘ ω.2.1.2.2.2 = ePts ω.2.1.2.2.2 := funext fun _ => (hmap _).symm
    have hlists_eq : (fun j b => (A_raw (quadCurve (RingOps.ofBinary h modulus) ω.1 ω.2.1.1 ω.2.1.2.1
          (binAbscissas h J j)) (ω.2.1.2.2.1 j) b).map (quotientValue modulus)) =
        fun j => A_F (quadCurve (RingOps.ofField F) (eVec ω.1) (eVec ω.2.1.1) (eVec ω.2.1.2.1)
          (quotientValue modulus (binAbscissas h J j))) (ω.2.1.2.2.1 j) := by
      funext j b; dsimp only [A_F]
      have hqc : eVec (quadCurve (RingOps.ofBinary h modulus) ω.1 ω.2.1.1 ω.2.1.2.1 (binAbscissas h J j)) =
          quadCurve (RingOps.ofField F) (eVec ω.1) (eVec ω.2.1.1) (eVec ω.2.1.2.1) (quotientValue modulus (binAbscissas h J j)) := by
        funext i; change e _ = _; rw [hmap, hhom.quadCurve_eq]
        congr 1 <;> exact funext fun _ => (hmap _).symm
      rw [← hqc, eVec.symm_apply_apply]; cases A_raw _ _ _ <;> simp [hmap]
    rw [hpts_eq, hrcz_eq, hlists_eq]; exact hzF
  cases hcz : curveDecodeValues (RingOps.ofBinary h modulus) (D := D) (W := sudanW J ρInv) h (binAbscissas h J)
      (fun j => A_raw (quadCurve (RingOps.ofBinary h modulus) ω.1 ω.2.1.1 ω.2.1.2.1
        (binAbscissas h J j)) (ω.2.1.2.2.1 j)) ω.2.1.2.2.2 zIdx with
  | none => rw [hcz] at hcd_eq; cases hcd_eq
  | some z =>
    rw [hcz, Option.map_some, Option.some.injEq] at hcd_eq
    refine ⟨zIdx, z, hcz, fun m => ?_⟩
    rw [hhom.localDecoder_eq, hcd_eq]
    have hmF := hallF m
    have hev_y : MvPolynomial.eval (eVec (ys m)) Z = MvPolynomial.eval (fun i => quotientValue modulus (ys m i)) Z :=
      congrArg (fun f => MvPolynomial.eval f Z) (funext fun i => hmap _)
    rw [← hev_y]
    have hpts_eq : quotientValue modulus ∘ binAbscissas h J = fun j => quotientValue modulus (binAbscissas h J j) := rfl
    have hrcz_eq : quotientValue modulus ∘ (ω.2.2 m).2.2.2 = ePts (ω.2.2 m).2.2.2 := funext fun _ => (hmap _).symm
    have ht0_eq : quotientValue modulus (ω.2.2 m).1 = e (ω.2.2 m).1 := (hmap _).symm
    have hlists_eq : (fun j b => (A_raw (pinnedCurveWithZero (RingOps.ofBinary h modulus) (ys m) ω.1 (ω.2.2 m).2.1
          (ω.2.2 m).1 (binAbscissas h J j)) ((ω.2.2 m).2.2.1 j) b).map (quotientValue modulus)) =
        fun j => A_F (pinnedCurveWithZero (RingOps.ofField F) (eVec (ys m)) (eVec ω.1) (eVec (ω.2.2 m).2.1)
          (e (ω.2.2 m).1) (quotientValue modulus (binAbscissas h J j))) ((ω.2.2 m).2.2.1 j) := by
      funext j b; dsimp only [A_F]
      have hpc : eVec (pinnedCurveWithZero (RingOps.ofBinary h modulus) (ys m) ω.1 (ω.2.2 m).2.1 (ω.2.2 m).1 (binAbscissas h J j)) =
          pinnedCurveWithZero (RingOps.ofField F) (eVec (ys m)) (eVec ω.1) (eVec (ω.2.2 m).2.1) (e (ω.2.2 m).1) (quotientValue modulus (binAbscissas h J j)) := by
        funext i; change e _ = _; rw [hmap, hhom.pinnedCurveWithZero_eq]
        have hx : (quotientValue modulus ∘ ys m) = eVec (ys m) := funext fun _ => (hmap _).symm
        have ha : (quotientValue modulus ∘ ω.1) = eVec ω.1 := funext fun _ => (hmap _).symm
        have hv : (quotientValue modulus ∘ (ω.2.2 m).2.1) = eVec (ω.2.2 m).2.1 := funext fun _ => (hmap _).symm
        rw [hx, ha, hv, ht0_eq]
      rw [← hpc, eVec.symm_apply_apply]; cases A_raw _ _ _ <;> simp [hmap]
    rw [hpts_eq, hrcz_eq, ht0_eq, hlists_eq]; exact hmF

/-! ### Part 3: Main Theorem L3 (`InBPPNPBatch parityLanguage`) and collapse corollaries -/

set_option maxHeartbeats 400000 in
private theorem l3_parity_batch_of_caps (I : UniformWeakListInterface)
    (uCoins uSlots : Nat → Nat)
    (uQuery : (w : List Bool) → Transcript (uCoins w.length) → Fin (uSlots w.length) → List Bool)
    (uPost : (w : List Bool) → Transcript (uCoins w.length) → Bool → Transcript (uSlots w.length) → Bool)
    (htimed : Counts (id : List Bool → List Bool) (fun w => uCoins w.length) ∧
      Counts (id : List Bool → List Bool) (fun w => uSlots w.length) ∧
      Writes (rowInput (fun a : Σ w : List Bool, Transcript (uCoins w.length) => frame a.1 (List.ofFn a.2))
        (fun a => uSlots a.1.length)) (fun z => uQuery z.1.1 z.1.2 z.2) ∧
      Tests (fun z : Σ a : Σ w : List Bool, Transcript (uCoins w.length), Bool × Transcript (uSlots a.1.length) =>
        frame (frame z.1.1 (List.ofFn z.1.2)) (z.2.1 :: List.ofFn z.2.2)) (fun z => uPost z.1.1 z.1.2 z.2.1 z.2.2))
    (huComplete : ∀ (w : List Bool) (tp : Transcript (uCoins w.length)),
      uPost w tp (wordCircuitParity w) (fun sl => wordCircuitParity (uQuery w tp sl)) = true)
    (huSound : ∀ (w : List Bool) (K : Nat)
      (replyAt : Fin K → Fin (uSlots w.length) → List Bool → Bool)
      (b : Bool), b ≠ wordCircuitParity w →
      4 ^ K * eventCount (Fin K → Transcript (uCoins w.length))
        (fun tapes => ∀ c : Fin K, uPost w (tapes c) b
          (fun slot => replyAt c slot (uQuery w (tapes c) slot)) = true) ≤
        Fintype.card (Fin K → Transcript (uCoins w.length)))
    (padM NP ucCapP usCapP dCapP j0CapP kCapP h'CapP jCapP tCZP : Polynomial Nat)
    (K H' D J W : Nat → Nat)
    (hucCap : ∀ n, uCoins n ≤ ucCapP.eval n)
    (huqCap : ∀ (w : List Bool) (tp : Transcript (uCoins w.length))
      (sl : Fin (uSlots w.length)),
      (uQuery w tp sl).length ≤ padM.eval w.length)
    (hNP_eq : ∀ n, NP.eval n = padM.eval n + 15)
    (hNP_ge_base : ∀ n, I.base.cut ≤ NP.eval n)
    (hD_eq : ∀ n, D n = sudanD (I.base.deg.eval (NP.eval n)))
    (hK_eq : ∀ n, K n = Nat.clog 2 (sudanJ (I.alg.listSize.eval (NP.eval n)) (D n) (I.alg.rhoInv.eval (NP.eval n)) *
      (uSlots n * I.base.targets.eval (NP.eval n) + 1) + 1) + 10)
    (hH'_eq : ∀ n, H' n = uSlots n * K n * I.base.targets.eval (NP.eval n))
    (hJ_eq : ∀ n, J n = sudanJ (I.alg.listSize.eval (NP.eval n)) (D n) (I.alg.rhoInv.eval (NP.eval n)) * (H' n + 1))
    (hW_eq : ∀ n, W n = sudanW (J n) (I.alg.rhoInv.eval (NP.eval n)))
    (hK_le : ∀ n, K n ≤ kCapP.eval n)
    (hH'_le : ∀ n, H' n ≤ h'CapP.eval n)
    (hJ_le : ∀ n, J n ≤ jCapP.eval n)
    (htCZ_ge : ∀ n, czRounds ((H' n + 1) * (D n + 1) * (W n / D n) ^ 2) ≤ tCZP.eval n)
    (hfield_all : ∀ n, max I.cutL3 I.base.cut ≤ n →
      100000 * J n * (H' n + 1) ≤ 2 ^ I.base.fieldBits.eval (NP.eval n) - 1)
    (h20lt_all : ∀ n, 20 * (W n / D n) < 4 ^ K n) :
    InBPPNPBatch parityLanguage := by
  have _ := (usCapP, dCapP, j0CapP)
  let sP := I.base.dim.comp NP
  let hP := I.base.fieldBits.comp NP
  let dP := I.base.deg.comp NP
  let HP := I.base.targets.comp NP
  let BP := I.alg.listSize.comp NP
  let ρP := I.alg.rhoInv.comp NP
  let cAP := I.alg.coins.comp NP
  let qAP := I.alg.slots.comp NP
  let baseCoinP : Polynomial Nat := sP * hP + (sP * hP + (jCapP * cAP + tCZP * hP))
  let tgtCoinP : Polynomial Nat := hP + (sP * hP + (jCapP * cAP + tCZP * hP))
  let coinsP : Polynomial Nat := kCapP * ucCapP + (sP * hP + (baseCoinP + h'CapP * tgtCoinP))
  let sF (n : Nat) := I.base.dim.eval (NP.eval n)
  let hF (n : Nat) := I.base.fieldBits.eval (NP.eval n)
  let HF (n : Nat) := I.base.targets.eval (NP.eval n)
  let BF (n : Nat) := I.alg.listSize.eval (NP.eval n)
  let cAF (n : Nat) := I.alg.coins.eval (NP.eval n)
  let qAF (n : Nat) := I.alg.slots.eval (NP.eval n)
  let baseCoinLen (n : Nat) := sF n * hF n + (sF n * hF n + (jCapP.eval n * cAF n + tCZP.eval n * hF n))
  let tgtCoinLen (n : Nat) := hF n + (sF n * hF n + (jCapP.eval n * cAF n + tCZP.eval n * hF n))
  let coinsLen (n : Nat) := kCapP.eval n * ucCapP.eval n +
    (sF n * hF n + (baseCoinP.eval n + h'CapP.eval n * tgtCoinP.eval n))
  have hbc_eq (n : Nat) : baseCoinP.eval n = baseCoinLen n := by
    simp only [baseCoinP, baseCoinLen, sP, hP, cAP, sF, hF, cAF, eval_add, eval_mul, eval_comp]
  have htc_eq (n : Nat) : tgtCoinP.eval n = tgtCoinLen n := by
    simp only [tgtCoinP, tgtCoinLen, sP, hP, cAP, sF, hF, cAF, eval_add, eval_mul, eval_comp]
  have hco_eq (n : Nat) : coinsP.eval n = coinsLen n := by
    simp only [coinsP, coinsLen, sP, hP, sF, hF, eval_add, eval_mul, eval_comp]
  let numSlots (n : Nat) := (1 + H' n) * J n * qAF n
  have hadvB_eq (n : Nat) : (fun _ : Fin (I.base.advLen.eval n) => false) = I.base.embAdv n :=
    funext fun i => False.elim (by simpa [I.baseNoAdv] using i.isLt)
  have hadvA_eq (n : Nat) : (fun _ : Fin (I.alg.advLen.eval n) => false) = I.alg.adv n :=
    funext fun i => False.elim (by simpa [I.algNoAdv] using i.isLt)
  -- Coin unpackers
  let uP1 (n : Nat) (r : Transcript (coinsP.eval n)) :=
    readPair (m := kCapP.eval n * ucCapP.eval n)
      (n := sF n * hF n + (baseCoinP.eval n + h'CapP.eval n * tgtCoinP.eval n)) (trCast (hco_eq n) r)
  let uRUC (n : Nat) (r : Transcript (coinsP.eval n)) (c : Fin (K n)) : Transcript (uCoins n) :=
    let row := AdaptiveSATBlocks.readTable (uP1 n r).1 ⟨c.val, c.isLt.trans_le (hK_le n)⟩
    fun i => row ⟨i.val, i.isLt.trans_le (hucCap n)⟩
  let uChk (n : Nat) (r : Transcript (coinsP.eval n)) : Fin (sF n) → Coefficients (hF n) :=
    transcriptToFieldVec (sF n) (hF n) (readPair (m := sF n * hF n) (uP1 n r).2).1
  let uBCRaw (n : Nat) (r : Transcript (coinsP.eval n)) : Transcript (baseCoinP.eval n) :=
    (readPair (m := baseCoinP.eval n) (readPair (m := sF n * hF n) (uP1 n r).2).2).1
  let uBC (n : Nat) (r : Transcript (coinsP.eval n)) :=
    let b1 := readPair (m := sF n * hF n) (trCast (hbc_eq n) (uBCRaw n r))
    let b2 := readPair (m := sF n * hF n) b1.2
    let b3 := readPair (m := jCapP.eval n * cAF n) b2.2
    (transcriptToFieldVec (sF n) (hF n) b1.1,
     transcriptToFieldVec (sF n) (hF n) b2.1,
     fun j : Fin (J n) => AdaptiveSATBlocks.readTable b3.1 ⟨j.val, j.isLt.trans_le (hJ_le n)⟩,
     transcriptToFieldVec (tCZP.eval n) (hF n) b3.2)
  let uTCTab (n : Nat) (r : Transcript (coinsP.eval n)) : Transcript (h'CapP.eval n * tgtCoinP.eval n) :=
    (readPair (m := baseCoinP.eval n) (readPair (m := sF n * hF n) (uP1 n r).2).2).2
  let uTC (n : Nat) (r : Transcript (coinsP.eval n)) (m : Fin (H' n)) :=
    let raw := AdaptiveSATBlocks.readTable (uTCTab n r) ⟨m.val, m.isLt.trans_le (hH'_le n)⟩
    let t1 := readPair (m := hF n) (trCast (htc_eq n) raw)
    let t2 := readPair (m := sF n * hF n) t1.2
    let t3 := readPair (m := jCapP.eval n * cAF n) t2.2
    (transcriptToCoeff (hF n) t1.1,
     transcriptToFieldVec (sF n) (hF n) t2.1,
     fun j : Fin (J n) => AdaptiveSATBlocks.readTable t3.1 ⟨j.val, j.isLt.trans_le (hJ_le n)⟩,
     transcriptToFieldVec (tCZP.eval n) (hF n) t3.2)
  let padQ (n : Nat) (q : List Bool) : Transcript (NP.eval n) :=
    listToTranscript (padParity (padM.eval n) q) (by rw [padParity_length, hNP_eq])
  let targetY (w : List Bool) (r : Transcript (coinsP.eval w.length)) (m : Fin (H' w.length)) :
      Fin (sF w.length) → Coefficients (hF w.length) :=
    let m' : Fin (uSlots w.length * K w.length * HF w.length) := finCast (hH'_eq w.length) m
    let p := finProdFinEquiv.symm m'
    let sc := finProdFinEquiv.symm p.1
    I.base.embTarget (NP.eval w.length) (padQ w.length (uQuery w (uRUC w.length r sc.2) sc.1))
      (fun _ => false) (I.base.modulus (NP.eval w.length)) p.2
  let basePt (w : List Bool) (r : Transcript (coinsP.eval w.length)) (j : Fin (J w.length)) :=
    let n := w.length; let bc := uBC n r
    quadCurve (RingOps.ofBinary (hF n) (I.base.modulus (NP.eval n))) (uChk n r) bc.1 bc.2.1 (binAbscissas (hF n) (J n) j)
  let tgtPt (w : List Bool) (r : Transcript (coinsP.eval w.length)) (m : Fin (H' w.length)) (j : Fin (J w.length)) :=
    let n := w.length; let tc := uTC n r m
    pinnedCurveWithZero (RingOps.ofBinary (hF n) (I.base.modulus (NP.eval n))) (targetY w r m) (uChk n r) tc.2.1 tc.1 (binAbscissas (hF n) (J n) j)
  let askFn (w : List Bool) (r : Transcript (coinsP.eval w.length)) (idx : Fin (numSlots w.length)) : List Bool :=
    let n := w.length; let N := NP.eval n
    let p1 := finProdFinEquiv.symm idx
    let p2 := finProdFinEquiv.symm p1.1
    if hm : p2.1.val = 0 then
      let bc := uBC n r
      I.alg.ask N (basePt w r p2.2) (bc.2.2.1 p2.2) (fun _ => false) (I.base.modulus N) p1.2
    else
      let m : Fin (H' n) := ⟨p2.1.val - 1, by have hlt : p2.1.val < 1 + H' n := p2.1.isLt; omega⟩
      let tc := uTC n r m
      I.alg.ask N (tgtPt w r m p2.2) (tc.2.2.1 p2.2) (fun _ => false) (I.base.modulus N) p1.2
  let mIdx (n : Nat) (sl : Fin (uSlots n)) (copy : Fin (K n)) (tIdx : Fin (HF n)) : Fin (H' n) :=
    finCast (hH'_eq n).symm (finProdFinEquiv (finProdFinEquiv (sl, copy), tIdx))
  let passesBranch (w : List Bool) (r : Transcript (coinsP.eval w.length))
      (ans : Transcript (numSlots w.length)) (zIdx : Fin (W w.length / D w.length)) (b : Bool) : Bool :=
    let n := w.length; let N := NP.eval n
    let bc := uBC n r
    let baseLists : Fin (J n) → Fin (BF n) → Option (Coefficients (hF n)) := fun j =>
      let jAns : Transcript (qAF n) := fun q =>
        ans (finProdFinEquiv (finProdFinEquiv (⟨0, Nat.add_pos_left Nat.one_pos _⟩, j), q))
      I.alg.listOut N (basePt w r j) (bc.2.2.1 j) (fun _ => false) (I.base.modulus N) jAns
    match curveDecodeValues (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
        (binAbscissas (hF n) (J n)) baseLists bc.2.2.2 zIdx with
    | none => false
    | some z =>
      (List.finRange (K n)).all fun copy =>
        uPost w (uRUC n r copy) b fun sl =>
          let vals : Fin (HF n) → Coefficients (hF n) := fun tIdx =>
            let m : Fin (H' n) := mIdx n sl copy tIdx
            let tc := uTC n r m
            let lists : Fin (J n) → Fin (BF n) → Option (Coefficients (hF n)) := fun j =>
              let jAns : Transcript (qAF n) := fun q =>
                ans (finProdFinEquiv (finProdFinEquiv (⟨m.val + 1, by have hlt : m.val < H' w.length := m.isLt; omega⟩, j), q))
              I.alg.listOut N (tgtPt w r m j) (tc.2.2.1 j) (fun _ => false) (I.base.modulus N) jAns
            (localDecoder (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
              (binAbscissas (hF n) (J n)) lists tc.2.2.2 tc.1 z).getD (fun _ => 0)
          I.base.embCombine N (padQ n (uQuery w (uRUC n r copy) sl)) (fun _ => false) (I.base.modulus N) vals
  let postFn (w : List Bool) (r : Transcript (coinsP.eval w.length)) (ans : Transcript (numSlots w.length)) : Bool :=
    ((List.finRange (W w.length / D w.length)).any fun zIdx => passesBranch w r ans zIdx true) &&
    !((List.finRange (W w.length / D w.length)).any fun zIdx => passesBranch w r ans zIdx false)
  -- Compile `G` (query list generator) and `H` (post-processor) in `BitEmit`.
  let Dom := Σ w : List Bool, Transcript (coinsP.eval w.length)
  let src (a : Dom) := beforeInput a.1 a.2
  have mkParams : ∀ {A : Type} {sf : A → List Bool} {wv : A → List Bool}
      (hw : Writes sf wv) {rv : ∀ a, Transcript (coinsP.eval (wv a).length)}
      (hr : Writes sf (fun a => List.ofFn (rv a))),
      Counts sf (fun a => K (wv a).length) ∧ Counts sf (fun a => H' (wv a).length) ∧
      Counts sf (fun a => D (wv a).length) ∧ Counts sf (fun a => J (wv a).length) ∧
      Counts sf (fun a => W (wv a).length) ∧
      Counts sf (fun a => numSlots (wv a).length) ∧
      Writes sf (fun a => encField (I.base.modulus (NP.eval (wv a).length))) ∧
      Writes sf (fun a => List.ofFn (uP1 (wv a).length (rv a)).1) ∧
      Writes sf (fun a => encFieldVec (uChk (wv a).length (rv a))) ∧
      Writes sf (fun a => encFieldVec (uBC (wv a).length (rv a)).1) ∧
      Writes sf (fun a => encFieldVec (uBC (wv a).length (rv a)).2.1) ∧
      Writes sf (fun a => List.ofFn (readPair (m := jCapP.eval (wv a).length * cAF (wv a).length)
        (readPair (m := sF (wv a).length * hF (wv a).length)
          (readPair (m := sF (wv a).length * hF (wv a).length)
            (trCast (hbc_eq (wv a).length) (uBCRaw (wv a).length (rv a)))).2).2).1) ∧
      Writes sf (fun a => encFieldVec (uBC (wv a).length (rv a)).2.2.2) ∧
      Writes sf (fun a => List.ofFn (uTCTab (wv a).length (rv a))) := by
    intro A sf wv hw rv hr
    have hn := hw.length
    have hS : Counts sf (fun a => uSlots (wv a).length) := htimed.2.1.pull wv hw
    have hs : Counts sf (fun a => sF (wv a).length) := (Counts.eval hn sP).same fun _ => by simp only [sP, sF, eval_comp]
    have hh : Counts sf (fun a => hF (wv a).length) := (Counts.eval hn hP).same fun _ => by simp only [hP, hF, eval_comp]
    have hd := Counts.eval hn dP
    have hH : Counts sf (fun a => HF (wv a).length) := (Counts.eval hn HP).same fun _ => by simp only [HP, HF, eval_comp]
    have hB : Counts sf (fun a => BF (wv a).length) := (Counts.eval hn BP).same fun _ => by simp only [BP, BF, eval_comp]
    have hρ := Counts.eval hn ρP
    have hqA : Counts sf (fun a => qAF (wv a).length) := (Counts.eval hn qAP).same fun _ => by simp only [qAP, qAF, eval_comp]
    have hcA : Counts sf (fun a => cAF (wv a).length) := (Counts.eval hn cAP).same fun _ => by simp only [cAP, cAF, eval_comp]
    have h2d := Counts.mul (Counts.constant sf 2) hd
    have hD : Counts sf (fun a => D (wv a).length) :=
      (Writes.branch (Counts.le (Counts.constant sf 1) h2d) h2d (Counts.constant sf 1)).eq fun a => by
        dsimp only; rw [hD_eq]; simp only [sudanD, dP, eval_comp, decide_eq_true_eq, Nat.max_def]
        split_ifs <;> first | rfl
    have hJ0 := Counts.mul (Counts.mul (Counts.mul (Counts.constant sf 1000000) (Counts.add hB (Counts.constant sf 1)))
      (Counts.add hD (Counts.constant sf 1))) (Counts.mul hρ hρ)
    have hK : Counts sf (fun a => K (wv a).length) :=
      (Counts.add (Counts.clog (Counts.add (Counts.mul hJ0 (Counts.add (Counts.mul hS hH) (Counts.constant sf 1))) (Counts.constant sf 1))) (Counts.constant sf 10)).same fun a => by
        rw [hK_eq]; simp only [sudanJ, BF, ρP, HF, eval_comp, sq]
    have hH' : Counts sf (fun a => H' (wv a).length) :=
      (Counts.mul (Counts.mul hS hK) hH).same fun a => (hH'_eq (wv a).length).symm
    have hJ : Counts sf (fun a => J (wv a).length) :=
      (Counts.mul hJ0 (Counts.add hH' (Counts.constant sf 1))).same fun a => by
        rw [hJ_eq]; simp only [sudanJ, BF, ρP, eval_comp, sq]
    have hW : Counts sf (fun a => W (wv a).length) :=
      (Counts.div hJ (Counts.mul (Counts.constant sf 4) hρ)).same fun a => by
        rw [hW_eq]; simp only [sudanW, ρP, eval_comp]
    have hNS : Counts sf (fun a => numSlots (wv a).length) :=
      Counts.mul (Counts.mul (Counts.add (Counts.constant sf 1) hH') hJ) hqA
    have hMod : Writes sf (fun a => encField (I.base.modulus (NP.eval (wv a).length))) :=
      (I.modulusClocked.pull (fun a => List.replicate (NP.eval (wv a).length) false)
        (Writes.zeros (Counts.eval hn NP))).eq fun a => by
          have hl : (List.replicate (NP.eval (wv a).length) false).length = NP.eval (wv a).length := List.length_replicate
          have hgen : ∀ (m1 m2 : Nat), m1 = m2 →
              encField (I.base.modulus m1) = encField (I.base.modulus m2) := by rintro m _ rfl; rfl
          exact hgen _ _ hl
    have hr' : Writes sf (fun a => List.ofFn (trCast (hco_eq (wv a).length) (rv a))) :=
      hr.eq fun a => (list_ofFn_trCast (hco_eq (wv a).length) (rv a)).symm
    have hp1a := readPair_fst_writer (Counts.mul (Counts.eval hn kCapP) (Counts.eval hn ucCapP)) hr'
    have hp1b := readPair_snd_writer (Counts.mul (Counts.eval hn kCapP) (Counts.eval hn ucCapP)) hr'
    have hsh := Counts.mul hs hh
    have hp2a := readPair_fst_writer hsh hp1b
    have hp2b := readPair_snd_writer hsh hp1b
    have hp3a : Writes sf (fun a => List.ofFn (uBCRaw (wv a).length (rv a))) :=
      readPair_fst_writer (Counts.eval hn baseCoinP) hp2b
    have hp3b : Writes sf (fun a => List.ofFn (uTCTab (wv a).length (rv a))) :=
      readPair_snd_writer (Counts.eval hn baseCoinP) hp2b
    have hbc' : Writes sf (fun a => List.ofFn (trCast (hbc_eq (wv a).length) (uBCRaw (wv a).length (rv a)))) :=
      hp3a.eq fun a => (list_ofFn_trCast (hbc_eq (wv a).length) (uBCRaw (wv a).length (rv a))).symm
    have hb1a := readPair_fst_writer hsh hbc'
    have hb1b := readPair_snd_writer hsh hbc'
    have hb2a := readPair_fst_writer hsh hb1b
    have hb2b := readPair_snd_writer hsh hb1b
    have hb3a := readPair_fst_writer (Counts.mul (Counts.eval hn jCapP) hcA) hb2b
    have hb3b := readPair_snd_writer (Counts.mul (Counts.eval hn jCapP) hcA) hb2b
    exact ⟨hK, hH', hD, hJ, hW, hNS, hMod, hp1a,
      hp2a.eq fun _ => (transcriptToFieldVec_eq _).symm,
      hb1a.eq fun _ => (transcriptToFieldVec_eq _).symm,
      hb2a.eq fun _ => (transcriptToFieldVec_eq _).symm,
      hb3a, hb3b.eq fun _ => (transcriptToFieldVec_eq _).symm, hp3b⟩
  -- Build `G` via `writes_frameWords`.
  obtain ⟨hw0, hr0⟩ := read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2) (Writes.input src)
  obtain ⟨hK0, hH'0, _, hJ0, _, hNS0, hMod0, hRUC0, hChk0, hBU0, hBV0, hBRA0, _, hTC0⟩ := mkParams hw0 hr0
  have haskW : Writes (rowInput src fun a => numSlots a.1.length) (fun z => askFn z.1.1 z.1.2 z.2) := by
    let rk (a : Dom) := numSlots a.1.length
    have hn := Counts.row hw0.length rk
    have hidx := Counts.column src rk
    have hqA : Counts (rowInput src rk) (fun z => qAF z.1.1.length) := (Counts.eval hn qAP).same fun _ => by simp only [qAP, qAF, eval_comp]
    have hJ := Counts.row hJ0 rk; have hK := Counts.row hK0 rk
    have hH : Counts (rowInput src rk) (fun z => HF z.1.1.length) := (Counts.eval hn HP).same fun _ => by simp only [HP, HF, eval_comp]
    have hs : Counts (rowInput src rk) (fun z => sF z.1.1.length) := (Counts.eval hn sP).same fun _ => by simp only [sP, sF, eval_comp]
    have hh : Counts (rowInput src rk) (fun z => hF z.1.1.length) := (Counts.eval hn hP).same fun _ => by simp only [hP, hF, eval_comp]
    have hcA : Counts (rowInput src rk) (fun z => cAF z.1.1.length) := (Counts.eval hn cAP).same fun _ => by simp only [cAP, cAF, eval_comp]
    have hUC := htimed.1.pull (fun z : Rows rk => z.1.1) (hw0.row rk)
    have h1 := Counts.div hidx hqA; have hq := Counts.mod hidx hqA
    have hm1 := Counts.div h1 hJ; have hj := Counts.mod h1 hJ
    let hp1 (z : Rows rk) := finProdFinEquiv.symm z.2
    let hp2 (z : Rows rk) := finProdFinEquiv.symm (hp1 z).1
    have hjv : Counts (rowInput src rk) (fun z => (hp2 z).2.val) := hj.same fun z => by simp [hp1, hp2, finProdFinEquiv]
    have hm1v : Counts (rowInput src rk) (fun z => (hp2 z).1.val) := hm1.same fun z => by simp [hp1, hp2, finProdFinEquiv]
    have hqv : Counts (rowInput src rk) (fun z => (hp1 z).2.val) := hq.same fun z => by simp [hp1, finProdFinEquiv]
    have hpts := binAbscissas_writer hh hJ
    have hModW : Writes (rowInput src rk) (fun z => encField (I.base.modulus (NP.eval z.1.1.length))) := hMod0.row rk
    let ctx : BinaryCtx (rowInput src rk) := ⟨fun z => hF z.1.1.length, fun z => I.base.modulus (NP.eval z.1.1.length), hh, hModW⟩
    have hptJ := encFieldVec_get ctx hpts (fun z => (hp2 z).2) hjv
    have hNP := Counts.eval hn NP
    have hEmpA : Writes (rowInput src rk) (fun z => List.ofFn (fun _ : Fin (I.alg.advLen.eval (NP.eval z.1.1.length)) => false)) :=
      (Writes.fixed _ []).eq fun z => by simp [I.algNoAdv]
    refine Writes.decideCases (Counts.equal hm1v (Counts.constant _ 0)) ?_ ?_
    · let U := {z : Rows rk // (hp2 z).1.val = 0}
      let ctxU := ctx.reindex (Subtype.val : U → Rows rk)
      have hqc := quadCurve_writer ctxU (Writes.reindex hs Subtype.val)
        (Writes.reindex (hChk0.row rk) Subtype.val) (Writes.reindex (hBU0.row rk) Subtype.val)
        (Writes.reindex (hBV0.row rk) Subtype.val) (Writes.reindex hptJ Subtype.val)
      have hrAJ := readTable_writer (Writes.reindex hcA (Subtype.val : U → Rows rk))
        (Writes.reindex (hBRA0.row rk) (Subtype.val : U → Rows rk))
        (fun u : U => ⟨(hp2 u.1).2.val, (hp2 u.1).2.isLt.trans_le (hJ_le u.1.1.1.length)⟩)
        (Writes.reindex hjv (Subtype.val : U → Rows rk))
      have hNPu : Counts (fun u : U => rowInput src rk u.1) (fun u => NP.eval u.1.1.1.length) := Writes.reindex hNP Subtype.val
      have hqu : Counts (fun u : U => rowInput src rk u.1) (fun u => (hp1 u.1).2.val) := Writes.reindex hqv Subtype.val
      exact (I.alg.askClocked.pull (fun u : U => ⟨NP.eval u.1.1.1.length, basePt u.1.1.1 u.1.1.2 (hp2 u.1).2,
          (uBC u.1.1.1.length u.1.1.2).2.2.1 (hp2 u.1).2, fun _ => false,
          I.base.modulus (NP.eval u.1.1.1.length), (hp1 u.1).2⟩)
        (hNPu.unary.pair (hqc.pair (hrAJ.pair
          ((Writes.reindex hEmpA Subtype.val).pair ((Writes.reindex hModW Subtype.val).pair hqu.unary)))))).eq fun u => by
            dsimp only [askFn]; rw [dite_eq_left u.2]
    · let U := {z : Rows rk // (hp2 z).1.val ≠ 0}
      let ctxU := ctx.reindex (Subtype.val : U → Rows rk)
      let mU (u : U) : Fin (H' u.1.1.1.length) := ⟨(hp2 u.1).1.val - 1, by have := (hp2 u.1).1.isLt; have := u.2; omega⟩
      let mU' (u : U) := finCast (hH'_eq u.1.1.1.length) (mU u)
      have hmU : Counts (fun u : U => rowInput src rk u.1) (fun u => (mU u).val) :=
        Counts.sub (Writes.reindex hm1v Subtype.val) (Counts.constant _ 1)
      have hnu : Counts _ (fun u : U => u.1.1.1.length) := Writes.reindex hn Subtype.val
      have hHu : Counts _ (fun u : U => HF u.1.1.1.length) := Writes.reindex hH Subtype.val
      have hKu : Counts _ (fun u : U => K u.1.1.1.length) := Writes.reindex hK Subtype.val
      have hsc := Counts.div hmU hHu; have htIdx := Counts.mod hmU hHu
      have hsl := Counts.div hsc hKu; have hcp := Counts.mod hsc hKu
      have hrucRow := readTable_writer (Counts.eval hnu ucCapP) (Writes.reindex (hRUC0.row rk) Subtype.val)
        (fun u => ⟨(finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).2.val,
          (Fin.isLt _).trans_le (hK_le _)⟩) (hcp.same fun u => by simp [mU', HF, finProdFinEquiv, finCast_val])
      have hruc : Writes _ (fun u : U => List.ofFn (uRUC u.1.1.1.length u.1.1.2
          (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).2)) :=
        (hrucRow.take (Writes.reindex hUC Subtype.val)).eq fun u => take_prefix_transcript (hucCap _) _
      have hqry := htimed.2.2.1.pull (fun u : U => ⟨⟨u.1.1.1, uRUC u.1.1.1.length u.1.1.2
            (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).2⟩,
          (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).1⟩)
        ((hsl.same fun u => by simp [mU', HF, finProdFinEquiv, finCast_val]).unary.append ((Writes.reindex (hw0.row rk) Subtype.val).pair hruc))
      have hpad := padParity_writer (Counts.eval hnu padM) hqry
      have hpadT : Writes _ (fun u : U => List.ofFn (padQ u.1.1.1.length
          (uQuery u.1.1.1 (uRUC u.1.1.1.length u.1.1.2
            (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).2)
            (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).1))) :=
        hpad.eq fun u => (List.ext_getElem (by simp [padQ, padParity_length, hNP_eq]) fun i hi _ => by simp [padQ, listToTranscript]).symm
      have hEmpB : Writes (fun u : U => rowInput src rk u.1) (fun u : U => List.ofFn (fun _ : Fin (I.base.advLen.eval (NP.eval u.1.1.1.length)) => false)) :=
        (Writes.fixed (fun u : U => rowInput src rk u.1) []).eq fun u => by simp [I.baseNoAdv]
      have hModWu : Writes _ (fun u : U => encField (I.base.modulus (NP.eval u.1.1.1.length))) := Writes.reindex hModW Subtype.val
      have htgt := I.base.embTargetClocked.pull (fun u : U => ⟨NP.eval u.1.1.1.length,
          padQ u.1.1.1.length (uQuery u.1.1.1 (uRUC u.1.1.1.length u.1.1.2
            (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).2)
            (finProdFinEquiv.symm (finProdFinEquiv.symm (mU' u)).1).1),
          fun _ => false, I.base.modulus (NP.eval u.1.1.1.length), (finProdFinEquiv.symm (mU' u)).2⟩)
        (hpadT.pair (hEmpB.pair (hModWu.pair (htIdx.same fun u => by simp [mU', HF, finProdFinEquiv, finCast_val]).unary)))
      have htcRaw := readTable_writer (Counts.eval hnu tgtCoinP) (Writes.reindex (hTC0.row rk) Subtype.val)
        (fun u => ⟨(mU u).val, (mU u).isLt.trans_le (hH'_le _)⟩) hmU
      have htc' : Writes _ (fun u : U => List.ofFn (trCast (htc_eq u.1.1.1.length)
          (AdaptiveSATBlocks.readTable (uTCTab u.1.1.1.length u.1.1.2) ⟨(mU u).val, (mU u).isLt.trans_le (hH'_le _)⟩))) :=
        htcRaw.eq fun u => (list_ofFn_trCast (htc_eq u.1.1.1.length) _).symm
      have hhu := Writes.reindex hh (Subtype.val : U → Rows rk); have hsu := Writes.reindex hs (Subtype.val : U → Rows rk)
      have ht1a := readPair_fst_writer hhu htc'; have ht1b := readPair_snd_writer hhu htc'
      have ht2a := readPair_fst_writer (Counts.mul hsu hhu) ht1b; have ht2b := readPair_snd_writer (Counts.mul hsu hhu) ht1b
      have ht3a := readPair_fst_writer (Counts.mul (Counts.eval hnu jCapP) (Writes.reindex hcA (Subtype.val : U → Rows rk))) ht2b
      have hpc := pinnedCurveWithZero_writer ctxU hsu htgt
        (Writes.reindex (hChk0.row rk) (Subtype.val : U → Rows rk)) (ht2a.eq fun _ => (transcriptToFieldVec_eq _).symm)
        (ht1a.eq fun _ => (encField_transcriptToCoeff _).symm) (Writes.reindex hptJ (Subtype.val : U → Rows rk))
      have hrAJ := readTable_writer (Writes.reindex hcA (Subtype.val : U → Rows rk)) ht3a
        (fun u : U => ⟨(hp2 u.1).2.val, (hp2 u.1).2.isLt.trans_le (hJ_le _)⟩) (Writes.reindex hjv (Subtype.val : U → Rows rk))
      have hNPu : Counts _ (fun u : U => NP.eval u.1.1.1.length) := Writes.reindex hNP Subtype.val
      have hqu : Counts _ (fun u : U => (hp1 u.1).2.val) := Writes.reindex hqv Subtype.val
      exact (I.alg.askClocked.pull (fun u : U => ⟨NP.eval u.1.1.1.length, tgtPt u.1.1.1 u.1.1.2 (mU u) (hp2 u.1).2,
          (uTC u.1.1.1.length u.1.1.2 (mU u)).2.2.1 (hp2 u.1).2, fun _ => false,
          I.base.modulus (NP.eval u.1.1.1.length), (hp1 u.1).2⟩)
        (hNPu.unary.pair (hpc.pair (hrAJ.pair
          ((Writes.reindex hEmpA Subtype.val).pair (hModWu.pair hqu.unary)))))).eq fun u => by
            dsimp only [askFn]; rw [dite_eq_right u.2]
  obtain ⟨G, hG⟩ := writes_frameWords hNS0 (fun a i => askFn a.1 a.2 i) haskW
  -- Build `H` (post-processor).
  let PDom := Σ a : Dom, Transcript (numSlots a.1.length)
  let psrc (b : PDom) := src b.1 ++ List.ofFn b.2
  obtain ⟨hpb, hprest⟩ := read_frame (s := psrc) (w := fun b => b.1.1)
    (r := fun b => List.ofFn b.1.2 ++ List.ofFn b.2)
    ((Writes.input psrc).eq fun b => by simp [psrc, src, beforeInput, frame, List.append_assoc])
  have hpr : Writes psrc (fun b => List.ofFn b.1.2) :=
    (hprest.take (Counts.eval hpb.length coinsP)).eq fun _ => List.take_left' List.length_ofFn
  have hpans : Writes psrc (fun b => List.ofFn b.2) :=
    (hprest.drop (Counts.eval hpb.length coinsP)).eq fun _ => List.drop_left' List.length_ofFn
  obtain ⟨pK, pH', pD, pJ, pW, pNS, pMod, pRUC, pChk, pBU, pBV, pBRA, pBRCZ, pTC⟩ := mkParams hpb hpr
  have mkPassAny (claimB : Bool) : Tests psrc (fun b =>
      (List.finRange (W b.1.1.length / D b.1.1.length)).any fun zIdx => passesBranch b.1.1 b.1.2 b.2 zIdx claimB) := by
    let hn := hpb.length
    have hs : Counts psrc (fun b => sF b.1.1.length) := (Counts.eval hn sP).same fun _ => by simp only [sP, sF, eval_comp]
    have hh : Counts psrc (fun b => hF b.1.1.length) := (Counts.eval hn hP).same fun _ => by simp only [hP, hF, eval_comp]
    have hH : Counts psrc (fun b => HF b.1.1.length) := (Counts.eval hn HP).same fun _ => by simp only [HP, HF, eval_comp]
    have hB : Counts psrc (fun b => BF b.1.1.length) := (Counts.eval hn BP).same fun _ => by simp only [BP, BF, eval_comp]
    have hqA : Counts psrc (fun b => qAF b.1.1.length) := (Counts.eval hn qAP).same fun _ => by simp only [qAP, qAF, eval_comp]
    have hcA : Counts psrc (fun b => cAF b.1.1.length) := (Counts.eval hn cAP).same fun _ => by simp only [cAP, cAF, eval_comp]
    let htCZ := Counts.eval hn tCZP; let hNP := Counts.eval hn NP
    let ctx : BinaryCtx psrc := ⟨fun b => hF b.1.1.length, fun b => I.base.modulus (NP.eval b.1.1.length), hh, pMod⟩
    have hpts := binAbscissas_writer hh pJ
    have hWD := Counts.div pW pD
    have hbaseLists : Writes psrc (fun b => encOptFieldMat fun j : Fin (J b.1.1.length) =>
        I.alg.listOut (NP.eval b.1.1.length) (basePt b.1.1 b.1.2 j) ((uBC b.1.1.length b.1.2).2.2.1 j)
          (fun _ => false) (I.base.modulus (NP.eval b.1.1.length))
          (fun q => b.2 (finProdFinEquiv (finProdFinEquiv (⟨0, Nat.add_pos_left Nat.one_pos _⟩, j), q)))) := by
      let rj (b : PDom) := J b.1.1.length
      refine Writes.encVec_w pJ _ ?_
      let ctx1 := ctx.row rj
      have hptJ := encFieldVec_get ctx1 (hpts.row rj) (fun z => z.2) (Counts.column psrc rj)
      have hqc := quadCurve_writer ctx1 (Counts.row hs rj) (pChk.row rj) (pBU.row rj) (pBV.row rj) hptJ
      have hrAJ := readTable_writer (Counts.row hcA rj) (pBRA.row rj)
        (fun z => ⟨z.2.val, z.2.isLt.trans_le (hJ_le _)⟩) (Counts.column psrc rj)
      have hjAns := readTable_writer (Counts.row hqA rj) (hpans.row rj)
        (fun z => finProdFinEquiv (⟨0, Nat.add_pos_left Nat.one_pos _⟩, z.2))
        ((Counts.column psrc rj).same fun z => by simp [finProdFinEquiv])
      have hEmp1 : Writes (rowInput psrc rj) (fun z : Rows rj => List.ofFn (fun _ : Fin (I.alg.advLen.eval (NP.eval z.1.1.1.length)) => false)) :=
        (Writes.fixed (rowInput psrc rj) []).eq fun _ => by simp [I.algNoAdv]
      exact I.alg.listOutClocked.pull (fun z : Rows rj => ⟨NP.eval z.1.1.1.length, basePt z.1.1.1 z.1.1.2 z.2,
          (uBC z.1.1.1.length z.1.1.2).2.2.1 z.2, fun _ => false,
          I.base.modulus (NP.eval z.1.1.1.length), fun q => z.1.2 (finProdFinEquiv (finProdFinEquiv (⟨0, Nat.add_pos_left Nat.one_pos _⟩, z.2), q))⟩)
        ((Counts.row hNP rj).unary.pair (hqc.pair (hrAJ.pair (hEmp1.pair ((pMod.row rj).pair hjAns)))))
    have hCa := curveDecodeValues_writer ctx pJ hB pD pW htCZ hpts hbaseLists pBRCZ
    let rwd (b : PDom) := W b.1.1.length / D b.1.1.length
    have hbranch : Tests (rowInput psrc rwd) (fun y => passesBranch y.1.1.1 y.1.1.2 y.1.2 y.2 claimB) := by
      have hzSlot := encOptVec_get_w (fun _ => encField) (fun _ _ => encField_length _) (Counts.row hh rwd)
        (hCa.row rwd) (fun y => y.2) (Counts.column psrc rwd)
      have hzVal := encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun _ => encField_zero_eq _) hzSlot
      let rk (y : Rows rwd) := K y.1.1.1.length
      let decZ (y : Rows rwd) : Coefficients (hF y.1.1.1.length) :=
        (curveDecodeValues (RingOps.ofBinary (hF y.1.1.1.length) (I.base.modulus (NP.eval y.1.1.1.length)))
          (D := D y.1.1.1.length) (W := W y.1.1.1.length) (hF y.1.1.1.length)
          (binAbscissas (hF y.1.1.1.length) (J y.1.1.1.length))
          (fun j => I.alg.listOut (NP.eval y.1.1.1.length) (basePt y.1.1.1 y.1.1.2 j)
            ((uBC y.1.1.1.length y.1.1.2).2.2.1 j) (fun _ => false) (I.base.modulus (NP.eval y.1.1.1.length))
            (fun q => y.1.2 (finProdFinEquiv (finProdFinEquiv (⟨0, Nat.add_pos_left Nat.one_pos _⟩, j), q))))
          (uBC y.1.1.1.length y.1.1.2).2.2.2 y.2).getD (fun _ => 0)
      let tgtRow (y : Rows rwd) (copy : Fin (K y.1.1.1.length)) (sl : Fin (uSlots y.1.1.1.length))
          (tIdx : Fin (HF y.1.1.1.length)) (j : Fin (J y.1.1.1.length)) :
          Fin (BF y.1.1.1.length) → Option (Coefficients (hF y.1.1.1.length)) :=
        let m := mIdx y.1.1.1.length sl copy tIdx
        let tc := uTC y.1.1.1.length y.1.1.2 m
        I.alg.listOut (NP.eval y.1.1.1.length) (tgtPt y.1.1.1 y.1.1.2 m j)
          (tc.2.2.1 j) (fun _ => false) (I.base.modulus (NP.eval y.1.1.1.length))
          (fun q => y.1.2 (finProdFinEquiv (finProdFinEquiv (⟨m.val + 1, by have hlt : m.val < H' y.1.1.1.length := m.isLt; omega⟩, j), q)))
      let tgtVal (y : Rows rwd) (copy : Fin (K y.1.1.1.length)) (sl : Fin (uSlots y.1.1.1.length))
          (tIdx : Fin (HF y.1.1.1.length)) : Coefficients (hF y.1.1.1.length) :=
        let m := mIdx y.1.1.1.length sl copy tIdx
        let tc := uTC y.1.1.1.length y.1.1.2 m
        (localDecoder (RingOps.ofBinary (hF y.1.1.1.length) (I.base.modulus (NP.eval y.1.1.1.length)))
          (D := D y.1.1.1.length) (W := W y.1.1.1.length) (hF y.1.1.1.length)
          (binAbscissas (hF y.1.1.1.length) (J y.1.1.1.length))
          (tgtRow y copy sl tIdx) tc.2.2.2 tc.1 (decZ y)).getD (fun _ => 0)
      let slotVal (y : Rows rwd) (copy : Fin (K y.1.1.1.length)) (sl : Fin (uSlots y.1.1.1.length)) : Bool :=
        I.base.embCombine (NP.eval y.1.1.1.length)
          (padQ y.1.1.1.length (uQuery y.1.1.1 (uRUC y.1.1.1.length y.1.1.2 copy) sl))
          (fun _ => false) (I.base.modulus (NP.eval y.1.1.1.length)) (tgtVal y copy sl)
      let copyOk (y : Rows rwd) (copy : Fin (K y.1.1.1.length)) : Bool :=
        uPost y.1.1.1 (uRUC y.1.1.1.length y.1.1.2 copy) claimB (slotVal y copy)
      have hcopyAll : Tests (rowInput psrc rwd) (fun y => (List.finRange (K y.1.1.1.length)).all (copyOk y)) := by
        refine (Tests.allBits (Counts.row pK rwd) copyOk ?_).same fun _ => by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_ofFn, List.mem_finRange, true_implies, id_eq]
          exact ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩
        let srcC := rowInput (rowInput psrc rwd) rk
        have hwC := (hpb.row rwd).row rk
        have hnC := hwC.length
        have hS := htimed.2.1.pull (fun c : Rows rk => c.1.1.1.1) hwC
        have hUC := htimed.1.pull (fun c : Rows rk => c.1.1.1.1) hwC
        have hrucC : Writes srcC (fun c => List.ofFn (uRUC c.1.1.1.1.length c.1.1.1.2 c.2)) :=
          ((readTable_writer (Counts.eval hnC ucCapP) ((pRUC.row rwd).row rk)
            (fun c => ⟨c.2.val, c.2.isLt.trans_le (hK_le _)⟩) (Counts.column (rowInput psrc rwd) rk)).take hUC).eq fun _ =>
              take_prefix_transcript (hucCap _) _
        let rsl (c : Rows rk) := uSlots c.1.1.1.1.length
        let srcS := rowInput srcC rsl
        have hslBits : Writes srcC (fun c => List.ofFn (slotVal c.1 c.2)) := by
          refine Writes.digits hS (fun c sl => slotVal c.1 c.2 sl) ?_
          have hwS := hwC.row rsl
          have hnS := hwS.length
          let qOf (s : Rows rsl) := uQuery s.1.1.1.1.1 (uRUC s.1.1.1.1.1.length s.1.1.1.1.2 s.1.2) s.2
          have hqry : Writes srcS qOf :=
            htimed.2.2.1.pull (fun s : Rows rsl => ⟨⟨s.1.1.1.1.1, uRUC s.1.1.1.1.1.length s.1.1.1.1.2 s.1.2⟩, s.2⟩)
              ((Counts.column srcC rsl).unary.append (hwS.pair (hrucC.row rsl)))
          have hpadT : Writes srcS (fun s : Rows rsl => List.ofFn (padQ s.1.1.1.1.1.length (qOf s))) :=
            (padParity_writer (Counts.eval hnS padM) hqry).eq fun _ =>
              (List.ext_getElem (by simp [padQ, padParity_length, hNP_eq]) fun i hi _ => by simp [padQ, listToTranscript]).symm
          have hEmpB : Writes srcS (fun s : Rows rsl => List.ofFn (fun _ : Fin (I.base.advLen.eval (NP.eval s.1.1.1.1.1.length)) => false)) :=
            (Writes.fixed srcS []).eq fun _ => by simp [I.baseNoAdv]
          have hModS : Writes srcS (fun s : Rows rsl => encField (I.base.modulus (NP.eval s.1.1.1.1.1.length))) :=
            ((pMod.row rwd).row rk).row rsl
          let rt (s : Rows rsl) := HF s.1.1.1.1.1.length
          let srcT := rowInput srcS rt
          have hvals : Writes srcS (fun s : Rows rsl => encFieldVec (tgtVal s.1.1 s.1.2 s.2)) := by
            refine Writes.encVec_w (((hH.row rwd).row rk).row rsl) (fun s tIdx => encField (tgtVal s.1.1 s.1.2 s.2 tIdx)) ?_
            have hnT := Counts.row hnS rt
            have hhT := (((hh.row rwd).row rk).row rsl).row rt
            have hsT := (((hs.row rwd).row rk).row rsl).row rt
            have hJT := (((pJ.row rwd).row rk).row rsl).row rt
            have hBT := (((hB.row rwd).row rk).row rsl).row rt
            have hDT := (((pD.row rwd).row rk).row rsl).row rt
            have hWT := (((pW.row rwd).row rk).row rsl).row rt
            have htCZT := Counts.eval hnT tCZP
            have hcAT := (((hcA.row rwd).row rk).row rsl).row rt
            have hqAT := (((hqA.row rwd).row rk).row rsl).row rt
            have hNPT := Counts.eval hnT NP
            have hModT := hModS.row rt
            let ctxT : BinaryCtx srcT :=
              ⟨fun t => hF t.1.1.1.1.1.1.length, fun t => I.base.modulus (NP.eval t.1.1.1.1.1.1.length), hhT, hModT⟩
            let mT (t : Rows rt) : Fin (H' t.1.1.1.1.1.1.length) :=
              mIdx t.1.1.1.1.1.1.length t.1.2 t.1.1.2 t.2
            have hmT_c : Counts srcT (fun t : Rows rt => (mT t).val) :=
              (Counts.add (Counts.mul (Counts.add (Counts.mul (Counts.row (Counts.column srcC rsl) rt)
                (Counts.row (Counts.row ((pK.row rwd).row rk) rsl) rt))
                (Counts.row (Counts.row (Counts.column (rowInput psrc rwd) rk) rsl) rt))
                ((((hH.row rwd).row rk).row rsl).row rt)) (Counts.column srcS rt)).same fun t => by
                  simp [mT, mIdx, HF, finProdFinEquiv, finCast_val, Nat.mul_comm, Nat.add_comm]
            have htcRaw := readTable_writer (Counts.eval hnT tgtCoinP) ((((pTC.row rwd).row rk).row rsl).row rt)
              (fun t => ⟨(mT t).val, (mT t).isLt.trans_le (hH'_le _)⟩) hmT_c
            have htc' : Writes srcT (fun t : Rows rt => List.ofFn (trCast (htc_eq t.1.1.1.1.1.1.length)
                (AdaptiveSATBlocks.readTable (uTCTab t.1.1.1.1.1.1.length t.1.1.1.1.1.2) ⟨(mT t).val, (mT t).isLt.trans_le (hH'_le _)⟩))) :=
              htcRaw.eq fun t => (list_ofFn_trCast (htc_eq t.1.1.1.1.1.1.length) _).symm
            have ht1a := readPair_fst_writer hhT htc'; have ht1b := readPair_snd_writer hhT htc'
            have ht2a := readPair_fst_writer (Counts.mul hsT hhT) ht1b; have ht2b := readPair_snd_writer (Counts.mul hsT hhT) ht1b
            have ht3a := readPair_fst_writer (Counts.mul (Counts.eval hnT jCapP) hcAT) ht2b
            have ht3b := readPair_snd_writer (Counts.mul (Counts.eval hnT jCapP) hcAT) ht2b
            have hptsT := binAbscissas_writer hhT hJT
            have htgtT := I.base.embTargetClocked.pull (fun t : Rows rt => ⟨NP.eval t.1.1.1.1.1.1.length,
                padQ t.1.1.1.1.1.1.length (qOf t.1),
                fun _ => false, I.base.modulus (NP.eval t.1.1.1.1.1.1.length), t.2⟩)
              ((hpadT.row rt).pair ((hEmpB.row rt).pair (hModT.pair (Counts.column srcS rt).unary)))
            have hlistsT : Writes srcT (fun t : Rows rt => encOptFieldMat (tgtRow t.1.1.1 t.1.1.2 t.1.2 t.2)) := by
              let rj2 (t : Rows rt) := J t.1.1.1.1.1.1.length
              let srcJ := rowInput srcT rj2
              refine Writes.encVec_w hJT (fun t j => encOptVec (hF t.1.1.1.1.1.1.length) encField (tgtRow t.1.1.1 t.1.1.2 t.1.2 t.2 j)) ?_
              let ctxJ := ctxT.row rj2
              have hptJ := encFieldVec_get ctxJ (hptsT.row rj2) (fun u => u.2) (Counts.column srcT rj2)
              have hpc := pinnedCurveWithZero_writer ctxJ (Counts.row hsT rj2)
                (htgtT.row rj2) (((((pChk.row rwd).row rk).row rsl).row rt).row rj2)
                ((ht2a.row rj2).eq fun _ => (transcriptToFieldVec_eq _).symm)
                ((ht1a.row rj2).eq fun _ => (encField_transcriptToCoeff _).symm) hptJ
              have hrAJ := readTable_writer (Counts.row hcAT rj2) (ht3a.row rj2)
                (fun u => ⟨u.2.val, u.2.isLt.trans_le (hJ_le _)⟩) (Counts.column srcT rj2)
              have hslotJ := Counts.add (Counts.mul (Counts.add (Counts.row hmT_c rj2) (Counts.constant srcJ 1)) (Counts.row hJT rj2)) (Counts.column srcT rj2)
              have hjAns := readTable_writer (Counts.row hqAT rj2) (((((hpans.row rwd).row rk).row rsl).row rt).row rj2)
                (fun u => finProdFinEquiv (⟨(mT u.1).val + 1, by have hlt : (mT u.1).val < H' u.1.1.1.1.1.1.1.length := (mT u.1).isLt; omega⟩, u.2))
                (hslotJ.same fun u => by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
              have hEmpA2 : Writes srcJ (fun u : Rows rj2 => List.ofFn (fun _ : Fin (I.alg.advLen.eval (NP.eval u.1.1.1.1.1.1.1.length)) => false)) :=
                (Writes.fixed srcJ []).eq fun _ => by simp [I.algNoAdv]
              exact I.alg.listOutClocked.pull (fun u : Rows rj2 => ⟨NP.eval u.1.1.1.1.1.1.1.length,
                  tgtPt u.1.1.1.1.1.1.1 u.1.1.1.1.1.1.2 (mT u.1) u.2,
                  (uTC u.1.1.1.1.1.1.1.length u.1.1.1.1.1.1.2 (mT u.1)).2.2.1 u.2, fun _ => false,
                  I.base.modulus (NP.eval u.1.1.1.1.1.1.1.length),
                  fun q => u.1.1.1.1.1.2 (finProdFinEquiv (finProdFinEquiv (⟨(mT u.1).val + 1, by have hlt : (mT u.1).val < H' u.1.1.1.1.1.1.1.length := (mT u.1).isLt; omega⟩, u.2), q))⟩)
                ((Counts.row hNPT rj2).unary.pair ((hpc.eq fun u => by dsimp only [tgtPt, targetY, qOf, mT, mIdx, finCast]; simp only [Fin.eta, Equiv.symm_apply_apply]; rfl).pair
                  (hrAJ.pair (hEmpA2.pair ((hModT.row rj2).pair hjAns)))))
            exact encOpt_getD_w (fun _ => encField) (fun _ _ => 0) (fun _ => encField_zero_eq _)
              (localDecoder_writer ctxT hJT hBT hDT hWT htCZT hptsT hlistsT
                (ht3b.eq fun _ => (transcriptToFieldVec_eq _).symm)
                (ht1a.eq fun _ => (encField_transcriptToCoeff _).symm)
                (((hzVal.row rk).row rsl).row rt))
          exact I.base.embCombineClocked.pull (fun s : Rows rsl => ⟨NP.eval s.1.1.1.1.1.length,
              padQ s.1.1.1.1.1.length (qOf s), fun _ => false,
              I.base.modulus (NP.eval s.1.1.1.1.1.length), tgtVal s.1.1 s.1.2 s.2⟩)
            (hpadT.pair (hEmpB.pair (hModS.pair hvals)))
        exact htimed.2.2.2.pull (fun c : Rows rk => ⟨⟨c.1.1.1.1, uRUC c.1.1.1.1.length c.1.1.1.2 c.2⟩, claimB, slotVal c.1 c.2⟩)
          ((hwC.pair hrucC).pair ((Writes.fixed srcC [claimB]).append hslBits))
      refine (Tests.and (Writes.encOpt_isSome hzSlot) hcopyAll).same fun y => ?_
      dsimp only [passesBranch, copyOk, slotVal, tgtVal, tgtRow, decZ]
      cases curveDecodeValues (RingOps.ofBinary _ _) (D := D _) (W := W _) _ _ _ _ y.2 <;> rfl
    exact ((Tests.allBits hWD (fun b z => !passesBranch b.1.1 b.1.2 b.2 z claimB) hbranch.not).not).same fun b => by
      by_cases hex : ∃ z : Fin (rwd b), passesBranch b.1.1 b.1.2 b.2 z claimB = true
      · obtain ⟨z, hz⟩ := hex
        have h1 : (List.ofFn fun z : Fin (rwd b) => !passesBranch b.1.1 b.1.2 b.2 z claimB).all id = false :=
          List.all_eq_false.mpr ⟨false, List.mem_ofFn.mpr ⟨z, by simp [hz]⟩, by decide⟩
        have h2 : (List.finRange (rwd b)).any (fun z => passesBranch b.1.1 b.1.2 b.2 z claimB) = true :=
          List.any_eq_true.mpr ⟨z, List.mem_finRange _, hz⟩
        dsimp only [rwd] at h1 h2; rw [h1, h2]; rfl
      · have hall : ∀ z : Fin (rwd b), passesBranch b.1.1 b.1.2 b.2 z claimB = false :=
          fun z => Bool.eq_false_iff.mpr fun hz => hex ⟨z, hz⟩
        have h1 : (List.ofFn fun z : Fin (rwd b) => !passesBranch b.1.1 b.1.2 b.2 z claimB).all id = true :=
          List.all_eq_true.mpr fun x hx => by obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hx; simp [hall z]
        have h2 : (List.finRange (rwd b)).any (fun z => passesBranch b.1.1 b.1.2 b.2 z claimB) = false :=
          List.any_eq_false.mpr fun z _ => by simp [hall z]
        dsimp only [rwd] at h1 h2; rw [h1, h2]; rfl
  obtain ⟨H, hH⟩ := (mkPassAny true).and (mkPassAny false).not
  obtain ⟨M, rawTime, hM⟩ := nonadaptive_machine G H
  let inLenP : Polynomial Nat := C 2 * X + 1 + coinsP
  refine eventually_batch_np_iff.mp ⟨CircuitSATGeneratorTM.SAT, sat_in_np, max I.cutL3 I.base.cut, M, coinsP, rawTime.comp inLenP, fun w hw => ?_⟩
  let n := w.length
  let N := NP.eval n
  let qs (r : Transcript (coinsP.eval n)) := List.ofFn (askFn w r)
  let out (A : List Bool → Bool) (r : Transcript (coinsP.eval n)) := postFn w r fun i => A (askFn w r i)
  refine ⟨qs, out, fun A r => ?_, ?_⟩
  · have htr := hM A (src ⟨w, r⟩) (qs r) (hG ⟨w, r⟩)
    have hl : (src ⟨w, r⟩).length = inLenP.eval n := by
      simp only [src, beforeInput, frame, List.length_append, unary_length, List.length_ofFn, inLenP,
        eval_add, eval_mul, eval_C, eval_X, eval_one, n]; omega
    have hout : H.generate (src ⟨w, r⟩ ++ (qs r).map A) = [out A r] := by
      rw [show (qs r).map A = List.ofFn (fun i => A (askFn w r i)) from List.map_ofFn]
      exact hH ⟨⟨w, r⟩, fun i => A (askFn w r i)⟩
    rw [eval_comp, ← hl, ← hout]; exact htr
  · -- Error bound `< 1/20 + 1/20 = 1/10 ≤ 1/3`
    have hchar_sat : characteristic CircuitSATGeneratorTM.SAT = answerBit := rfl
    have hchar_par : characteristic parityLanguage w = wordCircuitParity w := by
      unfold characteristic parityLanguage
      cases h : wordCircuitParity w <;> simp
    rw [hchar_sat, hchar_par]
    let truth := wordCircuitParity w
    let trueAns (r : Transcript (coinsP.eval n)) : Transcript (numSlots n) := fun i => answerBit (askFn w r i)
    let bad1 (r : Transcript (coinsP.eval n)) : Prop :=
      ∀ zIdx : Fin (W n / D n), passesBranch w r (trueAns r) zIdx truth = false
    let bad2 (r : Transcript (coinsP.eval n)) : Prop :=
      ∃ zIdx : Fin (W n / D n), passesBranch w r (trueAns r) zIdx (!truth) = true
    have hsplit : eventCount (Transcript (coinsP.eval n)) (fun r => out answerBit r ≠ truth) ≤
        eventCount (Transcript (coinsP.eval n)) bad1 + eventCount (Transcript (coinsP.eval n)) bad2 := by
      classical
      have hc : ∀ (Q : Transcript (coinsP.eval n) → Prop) [DecidablePred Q],
          eventCount _ Q = (Finset.univ.filter Q).card := fun Q _ => by unfold eventCount; congr 1; ext _; simp
      rw [hc _, hc bad1, hc bad2]
      refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
      have hne := (Finset.mem_filter.mp hr).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      dsimp only [out, postFn] at hne
      by_cases h1 : bad1 r
      · exact .inl ⟨Finset.mem_univ _, h1⟩
      · right; refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [bad1, bad2] at h1 ⊢; push Not at h1
        obtain ⟨zIdx, hz⟩ := h1
        have hzt : passesBranch w r (trueAns r) zIdx truth = true := Bool.eq_true_of_not_eq_false hz
        change (((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z true) &&
          !((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z false)) ≠ truth at hne
        cases ht : truth <;> simp only [ht, Bool.not_true, Bool.not_false] at hne hzt ⊢
        · have hpt : ((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z true) = true := by
            cases h : ((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z true)
            · simp [h] at hne
            · rfl
          obtain ⟨z, _, hzv⟩ := List.any_eq_true.mp hpt
          exact ⟨z, hzv⟩
        · have hpt : ((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z true) = true :=
            List.any_eq_true.mpr ⟨zIdx, List.mem_finRange _, hzt⟩
          rw [hpt, Bool.true_and] at hne
          have hpf : ((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z false) = true := by
            cases h : ((List.finRange (W n / D n)).any fun z => passesBranch w r (trueAns r) z false)
            · simp [h] at hne
            · rfl
          obtain ⟨z, _, hzv⟩ := List.any_eq_true.mp hpf
          exact ⟨z, hzv⟩
    -- Equivalence factoring `Transcript (coinsP.eval n)` into `(RUC × (Chk × BaseC × TgtC)) × Pad`
    let RUCT := Fin (K n) → Transcript (uCoins n)
    let ChkT := Fin (sF n) → Coefficients (hF n)
    let BaseC := L3BaseC (sF n) (hF n) (J n) (tCZP.eval n) (cAF n)
    let TgtC := L3TgtC (sF n) (hF n) (J n) (tCZP.eval n) (cAF n)
    let eRUC1 : Transcript (kCapP.eval n * ucCapP.eval n) ≃ RUCT × _ :=
      ((readTableEquiv _ _).trans (finPrefixEquiv (hK_le n))).trans
        ((Equiv.prodCongr ((Equiv.piCongrRight fun _ => finPrefixEquiv (hucCap n)).trans (Equiv.arrowProdEquivProdArrow _ _ _)) (Equiv.refl _)).trans
          (Equiv.prodAssoc _ _ _))
    let eBC1 : Transcript (baseCoinP.eval n) ≃ BaseC × _ :=
      (trCastEquiv (hbc_eq n)).trans
      ((readPairEquiv _ _).trans
      ((Equiv.prodCongr (transcriptToFieldVecEquiv _ _)
        ((readPairEquiv _ _).trans
        (Equiv.prodCongr (transcriptToFieldVecEquiv _ _)
          ((readPairEquiv _ _).trans
          (Equiv.prodCongr ((readTableEquiv _ _).trans (finPrefixEquiv (hJ_le n)))
            (transcriptToFieldVecEquiv _ _)))))).trans
      { toFun := fun ⟨u, ⟨v, ⟨⟨rA, rp⟩, rCZ⟩⟩⟩ => ((u, v, rA, rCZ), rp)
        invFun := fun ⟨(u, v, rA, rCZ), rp⟩ => ⟨u, ⟨v, ⟨⟨rA, rp⟩, rCZ⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))
    let eTC1 : Transcript (tgtCoinP.eval n) ≃ TgtC × _ :=
      (trCastEquiv (htc_eq n)).trans
      ((readPairEquiv _ _).trans
      ((Equiv.prodCongr (coeffEquiv _)
        ((readPairEquiv _ _).trans
        (Equiv.prodCongr (transcriptToFieldVecEquiv _ _)
          ((readPairEquiv _ _).trans
          (Equiv.prodCongr ((readTableEquiv _ _).trans (finPrefixEquiv (hJ_le n)))
            (transcriptToFieldVecEquiv _ _)))))).trans
      { toFun := fun ⟨t0, ⟨v, ⟨⟨rA, rp⟩, rCZ⟩⟩⟩ => ((t0, v, rA, rCZ), rp)
        invFun := fun ⟨(t0, v, rA, rCZ), rp⟩ => ⟨t0, ⟨v, ⟨⟨rA, rp⟩, rCZ⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))
    let eTCTab : Transcript (h'CapP.eval n * tgtCoinP.eval n) ≃ (Fin (H' n) → TgtC) × _ :=
      ((readTableEquiv _ _).trans (finPrefixEquiv (hH'_le n))).trans
        ((Equiv.prodCongr ((Equiv.piCongrRight fun _ => eTC1).trans (Equiv.arrowProdEquivProdArrow _ _ _)) (Equiv.refl _)).trans
          (Equiv.prodAssoc _ _ _))
    let eAll : Transcript (coinsP.eval n) ≃ (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) × _ :=
      (trCastEquiv (hco_eq n)).trans
      ((readPairEquiv _ _).trans
      ((Equiv.prodCongr eRUC1
        ((readPairEquiv _ _).trans
        (Equiv.prodCongr (transcriptToFieldVecEquiv _ _)
          ((readPairEquiv _ _).trans (Equiv.prodCongr eBC1 eTCTab))))).trans
      { toFun := fun ⟨⟨ru, p1⟩, ⟨chk, ⟨⟨bc, p2⟩, ⟨tc, p3⟩⟩⟩⟩ => ((ru, (chk, bc, tc)), (p1, p2, p3))
        invFun := fun ⟨(ru, (chk, bc, tc)), (p1, p2, p3)⟩ => ⟨⟨ru, p1⟩, ⟨chk, ⟨⟨bc, p2⟩, ⟨tc, p3⟩⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))
    let A_raw (pt : Fin (sF n) → Coefficients (hF n)) (ra : Transcript (cAF n)) (b : Fin (BF n)) :=
      I.alg.listOut N pt ra (fun _ => false) (I.base.modulus N)
        (fun q => answerBit (I.alg.ask N pt ra (fun _ => false) (I.base.modulus N) q)) b
    let passCore (ru : RUCT) (dec : ChkT × BaseC × (Fin (H' n) → TgtC)) (zIdx : Fin (W n / D n)) (b : Bool) : Bool :=
      match curveDecodeValues (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
          (binAbscissas (hF n) (J n))
          (fun j => A_raw (quadCurve (RingOps.ofBinary (hF n) (I.base.modulus N)) dec.1 dec.2.1.1 dec.2.1.2.1
            (binAbscissas (hF n) (J n) j)) (dec.2.1.2.2.1 j)) dec.2.1.2.2.2 zIdx with
      | none => false
      | some z =>
        (List.finRange (K n)).all fun copy =>
          uPost w (ru copy) b fun sl =>
            let vals : Fin (HF n) → Coefficients (hF n) := fun tIdx =>
              let m : Fin (H' n) := mIdx n sl copy tIdx
              let tc := dec.2.2 m
              let y := I.base.embTarget N (padQ n (uQuery w (ru copy) sl)) (fun _ => false) (I.base.modulus N) tIdx
              (localDecoder (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
                (binAbscissas (hF n) (J n))
                (fun j => A_raw (pinnedCurveWithZero (RingOps.ofBinary (hF n) (I.base.modulus N)) y dec.1 tc.2.1 tc.1
                  (binAbscissas (hF n) (J n) j)) (tc.2.2.1 j)) tc.2.2.2 tc.1 z).getD (fun _ => 0)
            I.base.embCombine N (padQ n (uQuery w (ru copy) sl)) (fun _ => false) (I.base.modulus N) vals
    have hpass_eq (r : Transcript (coinsP.eval n)) (zIdx : Fin (W n / D n)) (b : Bool) :
        passesBranch w r (trueAns r) zIdx b = passCore (eAll r).1.1 (eAll r).1.2 zIdx b := by
      have hru : (eAll r).1.1 = uRUC n r := by
        funext c i; rfl
      have hchk : (eAll r).1.2.1 = uChk n r := by
        funext i; rfl
      have hbc : (eAll r).1.2.2.1 = uBC n r := rfl
      have htc : (eAll r).1.2.2.2 = uTC n r := by
        funext m; rfl
      have hask0 (j : Fin (J w.length)) (q : Fin (qAF w.length)) :
          askFn w r (finProdFinEquiv (finProdFinEquiv (⟨0, Nat.add_pos_left Nat.one_pos _⟩, j), q)) =
            I.alg.ask (NP.eval w.length) (basePt w r j) ((uBC w.length r).2.2.1 j) (fun _ => false) (I.base.modulus (NP.eval w.length)) q := by
        dsimp only [askFn]; simp only [Equiv.symm_apply_apply, ↓reduceDIte]
      have haskM (m : Fin (H' w.length)) (j : Fin (J w.length)) (q : Fin (qAF w.length)) :
          askFn w r (finProdFinEquiv (finProdFinEquiv (⟨m.val + 1, by have hlt : m.val < H' w.length := m.isLt; omega⟩, j), q)) =
            I.alg.ask (NP.eval w.length) (tgtPt w r m j) ((uTC w.length r m).2.2.1 j) (fun _ => false) (I.base.modulus (NP.eval w.length)) q := by
        dsimp only [askFn]
        simp only [Equiv.symm_apply_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      have htgtM (sl : Fin (uSlots w.length)) (copy : Fin (K w.length)) (tIdx : Fin (HF w.length)) :
          targetY w r (mIdx w.length sl copy tIdx) =
            I.base.embTarget (NP.eval w.length) (padQ w.length (uQuery w (uRUC w.length r copy) sl)) (fun _ => false) (I.base.modulus (NP.eval w.length)) tIdx := by
        dsimp only [targetY, mIdx, finCast]; simp only [Fin.eta, Equiv.symm_apply_apply]
      have hdec : (eAll r).1.2 = (uChk n r, uBC n r, uTC n r) :=
        Prod.ext hchk (Prod.ext hbc htc)
      rw [hru, hdec]
      dsimp only [passesBranch, passCore, trueAns, A_raw]
      simp only [hask0, haskM, basePt, tgtPt]
      simp only [show mIdx n = mIdx w.length from rfl, htgtM]; rfl
    have hge_base : I.base.cut ≤ N := hNP_ge_base n
    have hfieldN : 100000 * J n * (H' n + 1) ≤ 2 ^ hF n - 1 := hfield_all n hw
    have hbad1_core : 20 * eventCount (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))
        (fun p => ∀ zIdx, passCore p.1 p.2 zIdx truth = false) ≤
        Fintype.card (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) := by
      let DecT := L3Omega (sF n) (hF n) (J n) (tCZP.eval n) (cAF n) (H' n)
      change 20 * eventCount (RUCT × DecT) (fun p => ∀ zIdx, passCore p.1 p.2 zIdx truth = false) ≤
        Fintype.card (RUCT × DecT)
      have hswap : eventCount (RUCT × DecT) (fun p => ∀ zIdx, passCore p.1 p.2 zIdx truth = false) =
          eventCount (DecT × RUCT) (fun p => ∀ zIdx, passCore p.2 p.1 zIdx truth = false) := by
        rw [← eventCount_congr_equiv (Equiv.prodComm RUCT DecT)]; rfl
      rw [hswap, eventCount_prod_sum (fun dec ru => ∀ zIdx, passCore ru dec zIdx truth = false), Fintype.card_prod, Finset.mul_sum]
      have hstep (ru : RUCT) : 20 * eventCount DecT (fun dec => ∀ zIdx, passCore ru dec zIdx truth = false) ≤ Fintype.card DecT := by
        have hhitA : Fintype.card ((Fin (sF n) → Coefficients (hF n)) × Transcript (cAF n)) ≤
            I.alg.rhoInv.eval N * eventCount ((Fin (sF n) → Coefficients (hF n)) × Transcript (cAF n))
              (fun p => ∃ b : Fin (BF n), (A_raw p.1 p.2 b).map (quotientValue (I.base.modulus N)) =
                some (MvPolynomial.eval (fun i => quotientValue (I.base.modulus N) (p.1 i)) (I.base.poly N))) := by
          simpa only [sF, hF, cAF, BF, A_raw, hadvA_eq] using I.alg.hit N hge_base
        have hcc := l3_completeness_core (s := sF n) (h := hF n)
          (B := BF n) (J := J n) (D := D n) (W := W n) (tCZ := tCZP.eval n)
          (cA := cAF n) (H' := H' n) (ρInv := I.alg.rhoInv.eval N)
          (I.base.posBits N hge_base) (by rw [hD_eq]; simp [sudanD]) (I.alg.rhoPos N hge_base)
          (by rw [hJ_eq]) (hW_eq n) hfieldN (htCZ_ge n)
          (I.base.modulus N) (I.base.irred N hge_base) (I.base.poly N)
          (by have := I.base.polyDeg N; rw [hD_eq]; dsimp only [N] at *; simp [sudanD]; omega)
          A_raw hhitA
          (fun m => let p := finProdFinEquiv.symm (finCast (hH'_eq n) m); let sc := finProdFinEquiv.symm p.1
            I.base.embTarget N (padQ n (uQuery w (ru sc.2) sc.1)) (fun _ => false) (I.base.modulus N) p.2)
        refine (Nat.mul_le_mul_left 20 (eventCount_mono fun dec hfail ⟨zIdx, z, hcz, hall⟩ => ?_)).trans hcc
        have hpf := hfail zIdx
        dsimp only [passCore] at hpf
        rw [hcz] at hpf
        obtain ⟨copy, _, hcf⟩ := List.all_eq_false.mp hpf
        have hrec : (fun sl => I.base.embCombine N (padQ n (uQuery w (ru copy) sl)) (fun _ => false) (I.base.modulus N) fun tIdx =>
              let m := mIdx n sl copy tIdx; let tc := dec.2.2 m
              let y := I.base.embTarget N (padQ n (uQuery w (ru copy) sl)) (fun _ => false) (I.base.modulus N) tIdx
              (localDecoder (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
                (binAbscissas (hF n) (J n))
                (fun j => A_raw (pinnedCurveWithZero (RingOps.ofBinary (hF n) (I.base.modulus N)) y dec.1 tc.2.1 tc.1
                  (binAbscissas (hF n) (J n) j)) (tc.2.2.1 j)) tc.2.2.2 tc.1 z).getD (fun _ => 0)) =
            fun sl => wordCircuitParity (uQuery w (ru copy) sl) := by
          funext sl
          rw [hadvB_eq N, I.base.embCorrect N hge_base]
          · have hqle : (uQuery w (ru copy) sl).length ≤ padM.eval n := huqCap w (ru copy) sl
            rw [show List.ofFn (padQ n (uQuery w (ru copy) sl)) = padParity (padM.eval n) (uQuery w (ru copy) sl) from
              List.ext_getElem (by simp [padQ, padParity_length, hNP_eq]) fun i hi _ => by simp [padQ, listToTranscript]]
            unfold characteristic parityLanguage
            rw [padParity_parity hqle]
            cases h : wordCircuitParity (uQuery w (ru copy) sl) <;> simp
          · intro tIdx
            have hm := hall (mIdx n sl copy tIdx)
            have hcast_m : finCast (hH'_eq n) (mIdx n sl copy tIdx) = finProdFinEquiv (finProdFinEquiv (sl, copy), tIdx) :=
              Fin.ext (by simp only [mIdx, finCast_val])
            simp only [hcast_m, Equiv.symm_apply_apply] at hm
            rw [hadvB_eq N] at hm
            let res := localDecoder (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
              (binAbscissas (hF n) (J n))
              (fun j => A_raw (pinnedCurveWithZero (RingOps.ofBinary (hF n) (I.base.modulus N))
                (I.base.embTarget N (padQ n (uQuery w (ru copy) sl)) (I.base.embAdv N) (I.base.modulus N) tIdx)
                dec.1 (dec.2.2 (mIdx n sl copy tIdx)).2.1 (dec.2.2 (mIdx n sl copy tIdx)).1
                (binAbscissas (hF n) (J n) j)) ((dec.2.2 (mIdx n sl copy tIdx)).2.2.1 j))
              (dec.2.2 (mIdx n sl copy tIdx)).2.2.2 (dec.2.2 (mIdx n sl copy tIdx)).1 z
            change res.map (quotientValue (I.base.modulus N)) = _ at hm
            change quotientValue (I.base.modulus N) (res.getD (fun _ => 0)) = _
            cases hres : res with
            | none => rw [hres] at hm; cases hm
            | some v => rw [hres, Option.map_some, Option.some.injEq] at hm; exact hm
        rw [hrec] at hcf
        exact hcf (huComplete w (ru copy))
      exact (Finset.sum_le_sum fun ru _ => hstep ru).trans
        (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, le_refl])
    have hbad2_core : 20 * eventCount (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))
        (fun p => ∃ zIdx, passCore p.1 p.2 zIdx (!truth) = true) ≤
        Fintype.card (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) := by
      have h4k_z (zIdx : Fin (W n / D n)) :
          4 ^ K n * eventCount (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))
            (fun p => passCore p.1 p.2 zIdx (!truth) = true) ≤
          Fintype.card (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) := by
        rw [eventCount_prod_sum (fun ru dec => passCore ru dec zIdx (!truth) = true), Fintype.card_prod, Finset.mul_sum]
        have hstep (dec : ChkT × BaseC × (Fin (H' n) → TgtC)) :
            4 ^ K n * eventCount RUCT (fun ru => passCore ru dec zIdx (!truth) = true) ≤ Fintype.card RUCT := by
          dsimp only [passCore]
          cases curveDecodeValues (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
              (binAbscissas (hF n) (J n))
              (fun j => A_raw (quadCurve (RingOps.ofBinary (hF n) (I.base.modulus N)) dec.1 dec.2.1.1 dec.2.1.2.1
                (binAbscissas (hF n) (J n) j)) (dec.2.1.2.2.1 j)) dec.2.1.2.2.2 zIdx with
          | none => simp [eventCount]
          | some z =>
            let replyAt (copy : Fin (K n)) (sl : Fin (uSlots n)) (q : List Bool) : Bool :=
              I.base.embCombine N (padQ n q) (fun _ => false) (I.base.modulus N) fun tIdx =>
                let m : Fin (H' n) := mIdx n sl copy tIdx
                let tc := dec.2.2 m
                let y := I.base.embTarget N (padQ n q) (fun _ => false) (I.base.modulus N) tIdx
                (localDecoder (RingOps.ofBinary (hF n) (I.base.modulus N)) (D := D n) (W := W n) (hF n)
                  (binAbscissas (hF n) (J n))
                  (fun j => A_raw (pinnedCurveWithZero (RingOps.ofBinary (hF n) (I.base.modulus N)) y dec.1 tc.2.1 tc.1
                    (binAbscissas (hF n) (J n) j)) (tc.2.2.1 j)) tc.2.2.2 tc.1 z).getD (fun _ => 0)
            have hwr : (!truth) ≠ wordCircuitParity w := by cases h : truth <;> simp [truth, h]
            exact (Nat.mul_le_mul_left _ (eventCount_mono fun ru h => by
              simpa only [List.all_eq_true, List.mem_finRange, true_implies] using h)).trans
              (huSound w (K n) replyAt (!truth) hwr)
        exact (Finset.sum_le_sum fun dec _ => hstep dec).trans
          (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm, le_refl])
      have hsum4 : 4 ^ K n * eventCount (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))
          (fun p => ∃ zIdx, passCore p.1 p.2 zIdx (!truth) = true) ≤
          (W n / D n) * Fintype.card (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) :=
        (Nat.mul_le_mul_left _ (eventCount_exists_fin_le _)).trans (by
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun zIdx _ => h4k_z zIdx).trans (by simp))
      have h20lt : 20 * (W n / D n) < 4 ^ K n := h20lt_all n
      let E2 := eventCount (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))
        (fun p => ∃ zIdx, passCore p.1 p.2 zIdx (!truth) = true)
      let C2 := Fintype.card (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))
      have hmul : 4 ^ K n * (20 * E2) ≤ 4 ^ K n * C2 := by
        calc 4 ^ K n * (20 * E2) = 20 * (4 ^ K n * E2) := by ring
          _ ≤ 20 * ((W n / D n) * C2) := Nat.mul_le_mul_left 20 hsum4
          _ = (20 * (W n / D n)) * C2 := by ring
          _ ≤ 4 ^ K n * C2 := Nat.mul_le_mul_right C2 (le_of_lt h20lt)
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 4))
    have hlift (P : (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) → Prop)
        (hP : 20 * eventCount (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))) P ≤
          Fintype.card (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC)))) :
        20 * eventCount (Transcript (coinsP.eval n)) (fun r => P (eAll r).1) ≤
          Fintype.card (Transcript (coinsP.eval n)) := by
      rw [eventCount_fst_equiv eAll P, Fintype.card_congr eAll,
        Fintype.card_prod (RUCT × (ChkT × BaseC × (Fin (H' n) → TgtC))), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hP
    have hb1 : 20 * eventCount (Transcript (coinsP.eval n)) bad1 ≤ Fintype.card (Transcript (coinsP.eval n)) := by
      rw [show eventCount (Transcript (coinsP.eval n)) bad1 =
          eventCount (Transcript (coinsP.eval n)) (fun r => ∀ zIdx, passCore (eAll r).1.1 (eAll r).1.2 zIdx truth = false) from
        congrArg (eventCount (Transcript (coinsP.eval n))) (funext fun r => propext (by simp only [bad1, hpass_eq]))]
      exact hlift _ hbad1_core
    have hb2 : 20 * eventCount (Transcript (coinsP.eval n)) bad2 ≤ Fintype.card (Transcript (coinsP.eval n)) := by
      rw [show eventCount (Transcript (coinsP.eval n)) bad2 =
          eventCount (Transcript (coinsP.eval n)) (fun r => ∃ zIdx, passCore (eAll r).1.1 (eAll r).1.2 zIdx (!truth) = true) from
        congrArg (eventCount (Transcript (coinsP.eval n))) (funext fun r => propext (by simp only [bad2, hpass_eq]))]
      exact hlift _ hbad2_core
    change 3 * eventCount (Transcript (coinsP.eval n)) (fun r => out answerBit r ≠ truth) ≤
      Fintype.card (Transcript (coinsP.eval n))
    omega

/-- **Theorem L3 (`§A.4`)**: A uniform (advice-free) weak-list interface for
`parityLanguage` places `parityLanguage` in `BPP^{NP}_∥` (`InBPPNPBatch parityLanguage`)
by combining a shared check-point candidate list with parallel de-advised
`UniformCheck` verification and capacity padding. -/
theorem l3_parity_batch (I : UniformWeakListInterface) : InBPPNPBatch parityLanguage := by
  have htimed := UniformCheck.timed
  obtain ⟨ucCapP, hucCap⟩ := unary_bound htimed.1
  obtain ⟨usCapP, husCap⟩ := unary_bound htimed.2.1
  obtain ⟨Gq, hGq⟩ := htimed.2.2.1
  let qInP : Polynomial Nat := (usCapP + 1) + (C 2 * X + 1 + ucCapP)
  let uqCapP : Polynomial Nat := (BitMachineCompose.sizeBound (timedGenerator Gq)).comp qInP
  have huqCap (w : List Bool) (tp : Transcript (UniformCheck.coins w.length)) (sl : Fin (UniformCheck.slots w.length)) :
      (UniformCheck.query w tp sl).length ≤ uqCapP.eval w.length := by
    have h1 := BitMachineCompose.output_length (timedGenerator Gq) (rowInput UniformCheck.seed UniformCheck.count ⟨⟨w, tp⟩, sl⟩)
    rw [hGq ⟨⟨w, tp⟩, sl⟩] at h1
    have h2 : (rowInput UniformCheck.seed UniformCheck.count ⟨⟨w, tp⟩, sl⟩).length ≤ qInP.eval w.length := by
      have hc := hucCap w.length; have hs := husCap w.length; have hsl := sl.isLt
      simp only [rowInput, UniformCheck.seed, frame, List.length_append, unary_length, List.length_ofFn,
        qInP, eval_add, eval_mul, eval_C, eval_X, eval_one]; omega
    exact h1.trans (by rw [show uqCapP.eval w.length = _ from eval_comp]; exact nat_polynomial_eval_monotone _ h2)
  let padM : Polynomial Nat := uqCapP + X + C I.base.cut
  let NP : Polynomial Nat := padM + C 15
  let dP := I.base.deg.comp NP; let HP := I.base.targets.comp NP
  let BP := I.alg.listSize.comp NP; let ρP := I.alg.rhoInv.comp NP
  let dCapP : Polynomial Nat := C 2 * dP + 1
  let j0CapP : Polynomial Nat := C 1000000 * (BP + 1) * (dCapP + 1) * ρP ^ 2
  let kCapP : Polynomial Nat := j0CapP * (usCapP * HP + 1) + 11
  let h'CapP : Polynomial Nat := usCapP * kCapP * HP
  let jCapP : Polynomial Nat := j0CapP * (h'CapP + 1)
  let tCZP : Polynomial Nat := C 10000 * (h'CapP + 1) * (dCapP + 1) * (jCapP + 1) ^ 2 + 1
  let degF := I.base.deg.eval; let tgtF := I.base.targets.eval
  let bF := I.alg.listSize.eval; let ρF := I.alg.rhoInv.eval
  let K (n : Nat) := l3Copies degF tgtF bF ρF n (NP.eval n)
  let H' (n : Nat) := l3Targets degF tgtF bF ρF n (NP.eval n)
  let D (n : Nat) := sudanD (degF (NP.eval n))
  let J (n : Nat) := l3J degF tgtF bF ρF n (NP.eval n)
  let W (n : Nat) := l3W degF tgtF bF ρF n (NP.eval n)
  have hD_le (n : Nat) : D n ≤ dCapP.eval n := by simp [D, sudanD, dCapP, dP, degF]
  have hj0 (n : Nat) : sudanJ (bF (NP.eval n)) (D n) (ρF (NP.eval n)) ≤ j0CapP.eval n := by
    simp only [sudanJ, j0CapP, BP, ρP, bF, ρF, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_comp]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hD_le n) 1))
  have hK_le (n : Nat) : K n ≤ kCapP.eval n := by
    have hcl := clog_two_le (sudanJ (bF (NP.eval n)) (D n) (ρF (NP.eval n)) * (UniformCheck.slots n * tgtF (NP.eval n) + 1) + 1)
    have hsh : UniformCheck.slots n * tgtF (NP.eval n) + 1 ≤ usCapP.eval n * HP.eval n + 1 := by
      rw [show HP.eval n = tgtF (NP.eval n) from by simp [HP, tgtF]]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (husCap n)) 1
    have hprod := Nat.mul_le_mul (hj0 n) hsh
    have hk_eq : kCapP.eval n = j0CapP.eval n * (usCapP.eval n * HP.eval n + 1) + 11 := by simp [kCapP]
    change Nat.clog 2 _ + 10 ≤ _; dsimp only [D] at hcl hprod; omega
  have hH'_le (n : Nat) : H' n ≤ h'CapP.eval n := by
    change UniformCheck.slots n * K n * tgtF (NP.eval n) ≤ _
    simp only [h'CapP, HP, tgtF, eval_mul, eval_comp]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (husCap n) (hK_le n))
  have hJ_le (n : Nat) : J n ≤ jCapP.eval n := by
    change sudanJ _ _ _ * (H' n + 1) ≤ _
    simp only [jCapP, eval_mul, eval_add, eval_one]
    exact Nat.mul_le_mul (hj0 n) (Nat.add_le_add_right (hH'_le n) 1)
  refine l3_parity_batch_of_caps I
    UniformCheck.coins UniformCheck.slots UniformCheck.query UniformCheck.post
    htimed (fun w tp => UniformCheck.complete w wordCircuitParity (fun _ => rfl) tp) l3_parallel_soundness
    padM NP ucCapP usCapP dCapP j0CapP kCapP h'CapP jCapP tCZP
    K H' D J W hucCap (fun w tp sl => (huqCap w tp sl).trans (by simp [padM]; omega))
    (fun n => by simp [NP]) (fun n => by simp [NP, padM]; omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hK_le hH'_le hJ_le (fun n => by
      have hWD : W n / D n ≤ jCapP.eval n + 1 :=
        (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans ((hJ_le n).trans (Nat.le_succ _)))
      have h1 : (H' n + 1) * (D n + 1) * (W n / D n) ^ 2 ≤ (h'CapP.eval n + 1) * (dCapP.eval n + 1) * (jCapP.eval n + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right (hH'_le n) 1) (Nat.add_le_add_right (hD_le n) 1))
          (Nat.pow_le_pow_left hWD 2)
      have h2 := clog_two_le (10000 * ((H' n + 1) * (D n + 1) * (W n / D n) ^ 2) + 1)
      have h3 := Nat.add_le_add_right (Nat.mul_le_mul_left 10000 h1) 1
      have hev : tCZP.eval n = 10000 * (h'CapP.eval n + 1) * (dCapP.eval n + 1) * (jCapP.eval n + 1) ^ 2 + 1 := by simp [tCZP]
      rw [czRounds, hev, Nat.mul_assoc 10000, Nat.mul_assoc 10000]; exact h2.trans h3)
    (fun n hn => I.fieldLarge n (NP.eval n) (le_trans (le_max_left _ _) hn) (by
      have hle : n + 15 ≤ NP.eval n := by simp [NP, padM]; omega
      have hbc : I.base.cut ≤ n := le_trans (le_max_right _ _) hn
      omega))
    (fun n => l3_copies_bound degF tgtF bF ρF n (NP.eval n))

/-- **Unconditional L3 structural consequences** (without `ArvindKoblerNPMVLowness`). -/
theorem l3_collapse_unconditional (I : UniformWeakListInterface) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP ∧ InBPPNP = InSigmaThree ∧
      InSigmaThree = InPiThree ∧ (∀ L, InPH L → InThetaThree L) :=
  h2_collapse_unconditional_third (l3_parity_batch I)

/-- **Full L3 / H2 collapse** under explicit `ArvindKoblerNPMVLowness`. -/
theorem l3_collapse (hak : ArvindKoblerNPMVLowness) (I : UniformWeakListInterface) :
    H2Collapse :=
  h2_collapse hak (l3_parity_batch I)

/-- Any superpolynomial binary extension field family (`SuperpolyField fieldBits`)
automatically satisfies `l3FieldAdequateAt` for all sufficiently large `n` and `N ≥ n + 15`. -/
theorem exp_field_adequate {fieldBits : Polynomial Nat} (hexp : SuperpolyField fieldBits)
    (deg targets listSize rhoInv : Polynomial Nat) :
    ∃ cutL3 : Nat, ∀ n N : Nat, cutL3 ≤ n → n + 15 ≤ N →
      l3FieldAdequateAt deg.eval fieldBits.eval targets.eval listSize.eval rhoInv.eval n N := by
  obtain ⟨usCapP, husCap⟩ := unary_bound UniformCheck.timed.2.1
  let dCap : Polynomial Nat := C 2 * deg + 1
  let j0Cap : Polynomial Nat := C 1000000 * (listSize + 1) * (dCap + 1) * rhoInv ^ 2
  let kCap : Polynomial Nat := j0Cap * (usCapP * targets + 1) + 11
  let h'Cap : Polynomial Nat := usCapP * kCap * targets
  let jCap : Polynomial Nat := j0Cap * (h'Cap + 1)
  let bigP : Polynomial Nat := C 100000 * jCap * (h'Cap + 1) + 1
  have hpoly_le : ∃ k : Nat, ∀ m : Nat, 2 ≤ m → bigP.eval m ≤ m ^ k := by
    let s := bigP.sum fun _ c => c
    refine ⟨bigP.natDegree + s + 1, fun m hm => ?_⟩
    have h1 : bigP.eval m ≤ s * m ^ bigP.natDegree := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; dsimp only [s]; rw [Polynomial.sum_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp i hi))
    have h2 : s ≤ m ^ (s + 1) := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ s))).le.trans (Nat.pow_le_pow_left hm _)
    calc bigP.eval m ≤ s * m ^ bigP.natDegree := h1
      _ ≤ m ^ (s + 1) * m ^ bigP.natDegree := Nat.mul_le_mul_right _ h2
      _ = m ^ (bigP.natDegree + s + 1) := by rw [← pow_add]; congr 1; omega
  obtain ⟨k, hk⟩ := hpoly_le
  obtain ⟨c, hc⟩ := hexp k
  refine ⟨c + 2, fun n N hn hN => ?_⟩
  have hS : UniformCheck.slots n ≤ usCapP.eval N :=
    (husCap n).trans (nat_polynomial_eval_monotone usCapP (by omega))
  have hD : sudanD (deg.eval N) ≤ dCap.eval N := by simp [sudanD, dCap]
  have hj0 : sudanJ (listSize.eval N) (sudanD (deg.eval N)) (rhoInv.eval N) ≤ j0Cap.eval N := by
    simp only [sudanJ, j0Cap, eval_mul, eval_C, eval_add, eval_one, eval_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hD 1))
  have hK : l3Copies deg.eval targets.eval listSize.eval rhoInv.eval n N ≤ kCap.eval N := by
    have hcl := clog_two_le (sudanJ (listSize.eval N) (sudanD (deg.eval N)) (rhoInv.eval N) * (UniformCheck.slots n * targets.eval N + 1) + 1)
    have hm := Nat.mul_le_mul hj0 (Nat.add_le_add_right (Nat.mul_le_mul_right (targets.eval N) hS) 1)
    have hev : kCap.eval N = j0Cap.eval N * (usCapP.eval N * targets.eval N + 1) + 11 := by simp [kCap]
    change Nat.clog 2 _ + 10 ≤ _; dsimp only; omega
  have hH' : l3Targets deg.eval targets.eval listSize.eval rhoInv.eval n N ≤ h'Cap.eval N := by
    change UniformCheck.slots n * _ * targets.eval N ≤ _
    simp only [h'Cap, eval_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hK)
  have hJ : l3J deg.eval targets.eval listSize.eval rhoInv.eval n N ≤ jCap.eval N := by
    change sudanJ _ _ _ * (_ + 1) ≤ _
    simp only [jCap, eval_mul, eval_add, eval_one]
    exact Nat.mul_le_mul hj0 (Nat.add_le_add_right hH' 1)
  have hbig : 100000 * l3J deg.eval targets.eval listSize.eval rhoInv.eval n N *
      (l3Targets deg.eval targets.eval listSize.eval rhoInv.eval n N + 1) + 1 ≤ bigP.eval N := by
    simp only [bigP, eval_add, eval_mul, eval_C, eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 100000 hJ) (Nat.add_le_add_right hH' 1)) 1
  have hpow := (hk N (by omega)).trans (hc N (by omega))
  have h2p := Nat.two_pow_pos (fieldBits.eval N)
  unfold l3FieldAdequateAt; dsimp only at hpow ⊢; omega

/-- **L3 collapse under a superpolynomial binary field family**. -/
theorem l3_collapse_exp_field (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase parityLanguage)
    (alg : WeakListAlgorithm base.dim base.fieldBits base.modulus base.cut base.poly)
    (hbase0 : base.advLen = 0) (halg0 : alg.advLen = 0)
    (hmod : Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length)))
    (hexp : SuperpolyField base.fieldBits) : H2Collapse := by
  obtain ⟨cutL3, hcut⟩ := exp_field_adequate hexp base.deg base.targets alg.listSize alg.rhoInv
  exact l3_collapse hak ⟨base, alg, hbase0, halg0, hmod, cutL3, fun n N hn hN =>
    hcut n N hn (by omega)⟩

/-- **Combined L2 + L3 theorem**: An adaptive batched SAT-oracle protocol for a
uniform `parityLanguage` polynomial base together with a uniform (advice-free)
trajectory predictor yields `InBPPNPBatch parityLanguage` (and full `H2Collapse`
under `ArvindKoblerNPMVLowness`). -/
theorem l2_l3_uniform_parity_batch (base : WeakListBase parityLanguage)
    (hbase0 : base.advLen = 0)
    (hmod : Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length)))
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus)
    (P : TrajectoryPredictor M) (hP0 : P.advLen = 0)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (cutL3 : Nat)
    (hfield : ∀ n N : Nat, cutL3 ≤ n → max n base.cut + 15 ≤ N →
      l3FieldAdequateAt base.deg.eval base.fieldBits.eval base.targets.eval
        P.listSize.eval rhoInv.eval n N) :
    InBPPNPBatch parityLanguage := by
  obtain ⟨A, hB, hA0, hρ⟩ := l2_extract_weak_list (poly := base.poly) M P base.cut rhoInv hrhoPos hhit
  exact l3_parity_batch ⟨base, A, hbase0, hA0.trans hP0, hmod, cutL3, fun n N hn hN => by
    rw [hB, hρ]; exact hfield n N hn hN⟩

/-- **Combined L2 + L3 full `H2Collapse` corollary** under explicit
`ArvindKoblerNPMVLowness`. -/
theorem l2_l3_uniform_parity_collapse (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase parityLanguage)
    (hbase0 : base.advLen = 0)
    (hmod : Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length)))
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus)
    (P : TrajectoryPredictor M) (hP0 : P.advLen = 0)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (cutL3 : Nat)
    (hfield : ∀ n N : Nat, cutL3 ≤ n → max n base.cut + 15 ≤ N →
      l3FieldAdequateAt base.deg.eval base.fieldBits.eval base.targets.eval
        P.listSize.eval rhoInv.eval n N) :
    H2Collapse :=
  h2_collapse hak (l2_l3_uniform_parity_batch base hbase0 hmod M P hP0 rhoInv hrhoPos hhit cutL3 hfield)

end NPOracle.WeakList
