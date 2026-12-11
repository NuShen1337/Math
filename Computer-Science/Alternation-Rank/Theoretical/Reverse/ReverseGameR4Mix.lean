import Theoretical.Reverse.ReverseGameR4Model
import Theoretical.Reverse.ReverseGameMinRankSearch
import Paper.RankPlanCircuit
import Theoretical.Games.TwoProverGame
import Theoretical.Reverse.Metric
import Mathlib.Data.Fintype.Pi

namespace NPOracle.ReverseGame

open Polynomial ThresholdEncoding ActualRankEncoding SATQueryCertificate
  ProjectionBucket BitEmit TwoProverGame

/-! ### R4: Uniform `MIP(2,1)` public-threshold mixture via `RankPlanCircuit` -/

theorem poly_eval_mono (P : Polynomial Nat) {a b : Nat} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem game_dims_le_encode (Γ : SuccinctTwoProverGame) :
    Γ.r + Γ.q₁ + Γ.q₂ + Γ.a₁ + Γ.a₂ ≤ (encodeGame Γ).length := by
  simp only [encodeGame, List.length_append, unary_length]; omega

theorem acceptedCount_equiv {T T' Q₁ Q₁' Q₂ Q₂' A₁ A₁' A₂ A₂' : Type}
    [Fintype T] [Fintype T']
    (G : TwoProverGame T Q₁ Q₂ A₁ A₂) (G' : TwoProverGame T' Q₁' Q₂' A₁' A₂')
    (eT : T' ≃ T) (eQ₁ : Q₁' ≃ Q₁) (eQ₂ : Q₂' ≃ Q₂) (eA₁ : A₁' ≃ A₁) (eA₂ : A₂' ≃ A₂)
    (hq1 : ∀ t, eQ₁ (G'.question₁ t) = G.question₁ (eT t))
    (hq2 : ∀ t, eQ₂ (G'.question₂ t) = G.question₂ (eT t))
    (hacc : ∀ t x y, G'.accept t x y = G.accept (eT t) (eA₁ x) (eA₂ y))
    {v : Nat} (hv : G.OptimalCount v) : G'.OptimalCount v := by
  classical
  have hcnt : ∀ (s₁' : Q₁' → A₁') (s₂' : Q₂' → A₂'),
      G'.acceptedCount (s₁', s₂') =
        G.acceptedCount (fun q => eA₁ (s₁' (eQ₁.symm q)), fun q => eA₂ (s₂' (eQ₂.symm q))) := by
    intro s₁' s₂'
    unfold acceptedCount eventCount
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv eT _ _ fun t => ?_
    simp only [hacc, ← hq1, ← hq2, Equiv.symm_apply_apply]
  obtain ⟨⟨s₁, s₂⟩, hs⟩ := hv.1
  refine ⟨⟨(fun q => eA₁.symm (s₁ (eQ₁ q)), fun q => eA₂.symm (s₂ (eQ₂ q))), ?_⟩, ?_⟩
  · rw [hcnt]
    have h1 : (fun q => eA₁ (eA₁.symm (s₁ (eQ₁ (eQ₁.symm q))))) = s₁ := by funext q; simp
    have h2 : (fun q => eA₂ (eA₂.symm (s₂ (eQ₂ (eQ₂.symm q))))) = s₂ := by funext q; simp
    rw [h1, h2]; exact hs
  · rintro ⟨s₁', s₂'⟩; rw [hcnt]; exact hv.2 _

private def takeTr {m n : Nat} (h : m ≤ n) (t : Transcript n) : Transcript m :=
  fun i => t ⟨i.val, i.isLt.trans_le h⟩

private def extTr {m n : Nat} (_h : m ≤ n) (t : Transcript m) : Transcript n :=
  fun i => if hi : i.val < m then t ⟨i.val, hi⟩ else false

def finEquivTr (n : Nat) : Fin (2 ^ n) ≃ Transcript n where
  toFun t := binaryTranscript n t.val
  invFun v := ⟨binaryValue v, binary_bound v⟩
  left_inv t := Fin.ext (by dsimp only; rw [binaryValue_encode, Nat.mod_eq_of_lt t.isLt])
  right_inv v := encode_binaryValue v

private def splitTrEquiv (m n : Nat) : Transcript (m + n) ≃ Transcript m × Transcript n where
  toFun v := (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨m + j.val, by omega⟩)
  invFun p := fun i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
  left_inv v := by
    funext i; by_cases h : i.val < m <;> simp [h]
    congr 1; exact Fin.ext (Nat.add_sub_of_le (by omega))
  right_inv p := by
    ext i
    · simp [i.isLt]
    · simp [show ¬ m + i.val < m by omega]

def padGame (Γ : SuccinctTwoProverGame) (B : Nat) :
    TwoProverGame (Transcript B) (Transcript B) (Transcript B) (Transcript B) (Transcript B) where
  question₁ t i := if hi : i.val < Γ.q₁ then
    (Γ.question₁ ⟨i.val, hi⟩).eval (fun j => if hj : j.val < B then t ⟨j.val, hj⟩ else false) else false
  question₂ t j := if hj : j.val < Γ.q₂ then
    (Γ.question₂ ⟨j.val, hj⟩).eval (fun k => if hk : k.val < B then t ⟨k.val, hk⟩ else false) else false
  accept t x y := Γ.accept.eval (join3
    (fun j => if hj : j.val < B then t ⟨j.val, hj⟩ else false)
    (fun i => if hi : i.val < B then x ⟨i.val, hi⟩ else false)
    (fun j => if hj : j.val < B then y ⟨j.val, hj⟩ else false))

theorem padGame_optimal (Γ : SuccinctTwoProverGame) (B : Nat)
    (hr : Γ.r ≤ B) (hq1 : Γ.q₁ ≤ B) (hq2 : Γ.q₂ ≤ B) (ha1 : Γ.a₁ ≤ B) (ha2 : Γ.a₂ ≤ B) :
    (padGame Γ B).OptimalCount (Γ.optCount * 2 ^ (B - Γ.r)) := by
  classical
  let Gt : TwoProverGame (Transcript Γ.r) (Transcript Γ.q₁) (Transcript Γ.q₂)
      (Transcript Γ.a₁) (Transcript Γ.a₂) :=
    { question₁ := fun t i => (Γ.question₁ i).eval t
      question₂ := fun t j => (Γ.question₂ j).eval t
      accept := fun t x y => Γ.accept.eval (join3 t x y) }
  have hGt : Gt.OptimalCount Γ.optCount :=
    acceptedCount_equiv Γ.toGame Gt (finEquivTr Γ.r).symm (.refl _) (.refl _) (.refl _) (.refl _)
      (fun t => by funext i; simp [Gt, SuccinctTwoProverGame.toGame, finEquivTr, encode_binaryValue])
      (fun t => by funext j; simp [Gt, SuccinctTwoProverGame.toGame, finEquivTr, encode_binaryValue])
      (fun t x y => by simp [Gt, SuccinctTwoProverGame.toGame, finEquivTr, encode_binaryValue])
      Γ.optCount_spec
  let eB : Transcript B ≃ Transcript Γ.r × Transcript (B - Γ.r) :=
    (Equiv.cast (congrArg Transcript (Nat.add_sub_of_le hr).symm)).trans (splitTrEquiv Γ.r (B - Γ.r))
  have htake : ∀ (t : Transcript B) (j : Fin Γ.r),
      (if hj : j.val < B then t ⟨j.val, hj⟩ else false) = (eB t).1 j := by
    intro t j
    have hj : j.val < B := j.isLt.trans_le hr
    simp only [hj, dite_true, eB, Equiv.trans_apply, splitTrEquiv, Equiv.coe_fn_mk, Equiv.cast_apply]
    have hc : ∀ (m : Nat) (h : B = m) (v : Transcript B) (k : Fin m),
        cast (congrArg Transcript h) v k = v ⟨k.val, h.symm ▸ k.isLt⟩ := by
      rintro _ rfl _ _; rfl
    exact (hc _ (Nat.add_sub_of_le hr).symm t ⟨j.val, by omega⟩).symm
  have hq1_eq : ∀ t : Transcript B, (padGame Γ B).question₁ t = extTr hq1 (Gt.question₁ (eB t).1) := by
    intro t; funext i; dsimp only [padGame, extTr, Gt]
    by_cases hi : i.val < Γ.q₁
    · simp only [hi, dite_true]; congr 1; funext j; exact htake t j
    · simp only [hi, dite_false]
  have hq2_eq : ∀ t : Transcript B, (padGame Γ B).question₂ t = extTr hq2 (Gt.question₂ (eB t).1) := by
    intro t; funext j; dsimp only [padGame, extTr, Gt]
    by_cases hj : j.val < Γ.q₂
    · simp only [hj, dite_true]; congr 1; funext k; exact htake t k
    · simp only [hj, dite_false]
  have hacc_eq : ∀ (t x y : Transcript B),
      (padGame Γ B).accept t x y = Gt.accept (eB t).1 (takeTr ha1 x) (takeTr ha2 y) := by
    intro t x y; dsimp only [padGame, Gt]; congr 1
    funext k; unfold join3 takeTr
    split
    · exact htake t _
    · rename_i h1
      by_cases h2 : k.val < Γ.r + Γ.a₁
      · simp only [h2, dite_true, show k.val - Γ.r < B by omega]
      · simp only [h2, dite_false, show k.val - (Γ.r + Γ.a₁) < B by have := k.isLt; omega, dite_true]
  have hcnt : ∀ (s₁ : Transcript B → Transcript B) (s₂ : Transcript B → Transcript B)
      (f₁ : Transcript Γ.q₁ → Transcript Γ.a₁) (f₂ : Transcript Γ.q₂ → Transcript Γ.a₂),
      (∀ q, takeTr ha1 (s₁ (extTr hq1 q)) = f₁ q) →
      (∀ q, takeTr ha2 (s₂ (extTr hq2 q)) = f₂ q) →
      (padGame Γ B).acceptedCount (s₁, s₂) = Gt.acceptedCount (f₁, f₂) * 2 ^ (B - Γ.r) := by
    intro s₁ s₂ f₁ f₂ hf1 hf2
    unfold acceptedCount eventCount
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    have hcard : Fintype.card (Transcript (B - Γ.r)) = 2 ^ (B - Γ.r) := by
      unfold Transcript; simp
    have hmul : ∀ c : Nat, (∑ _ : Transcript (B - Γ.r), c) = c * 2 ^ (B - Γ.r) := fun c => by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard, Nat.mul_comm]
    have h1 : ∀ (b : Bool) (d : Decidable (b = true)), @ite Nat (b = true) d 1 0 = b.toNat := by
      intro b d; cases b <;> cases d <;> simp_all
    trans (∑ t : Transcript B, ((padGame Γ B).accept t (s₁ ((padGame Γ B).question₁ t)) (s₂ ((padGame Γ B).question₂ t))).toNat)
    · exact Finset.sum_congr rfl fun _ _ => h1 _ _
    trans (∑ p : Transcript Γ.r × Transcript (B - Γ.r), (Gt.accept p.1 (f₁ (Gt.question₁ p.1)) (f₂ (Gt.question₂ p.1))).toNat)
    · exact Fintype.sum_equiv eB _ _ fun t => by rw [hacc_eq, hq1_eq, hq2_eq, hf1, hf2]
    trans (∑ a : Transcript Γ.r, (Gt.accept a (f₁ (Gt.question₁ a)) (f₂ (Gt.question₂ a))).toNat) * 2 ^ (B - Γ.r)
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, Nat.mul_comm]
    · exact congrArg (· * 2 ^ (B - Γ.r)) (Finset.sum_congr rfl fun _ _ => (h1 _ _).symm)
  obtain ⟨⟨f₁, f₂⟩, hf⟩ := hGt.1
  refine ⟨⟨(fun q => extTr ha1 (f₁ (takeTr hq1 q)), fun q => extTr ha2 (f₂ (takeTr hq2 q))), ?_⟩, ?_⟩
  · rw [hcnt _ _ f₁ f₂]
    · rw [hf]
    · intro q
      have h1 : takeTr hq1 (extTr hq1 q) = q := by funext i; simp [takeTr, extTr, i.isLt]
      rw [h1]; funext i; simp [takeTr, extTr, i.isLt]
    · intro q
      have h2 : takeTr hq2 (extTr hq2 q) = q := by funext i; simp [takeTr, extTr, i.isLt]
      rw [h2]; funext i; simp [takeTr, extTr, i.isLt]
  · rintro ⟨s₁, s₂⟩
    rw [hcnt s₁ s₂ (fun q => takeTr ha1 (s₁ (extTr hq1 q))) (fun q => takeTr ha2 (s₂ (extTr hq2 q)))
      (fun _ => rfl) (fun _ => rfl)]
    exact Nat.mul_le_mul_right _ (hGt.2 _)

private def dummyMixGame : SuccinctTwoProverGame :=
  ⟨0, 0, 0, 0, 0, fun i => i.elim0, fun i => i.elim0, BooleanCircuit.constant 0 false⟩

private theorem readGame_decode_parts {A : Type} {s bits : A → List Bool} (hb : Writes s bits) :
    let Γ := fun a => (readGame (bits a)).getD dummyMixGame
    Counts s (fun a => (Γ a).r) ∧
    Counts s (fun a => (Γ a).q₁) ∧
    Counts s (fun a => (Γ a).q₂) ∧
    Counts s (fun a => (Γ a).a₁) ∧
    Counts s (fun a => (Γ a).a₂) ∧
    Writes s (fun a => BitEmit.table (List.ofFn fun i => encodeCircuit ((Γ a).question₁ i))) ∧
    Writes s (fun a => BitEmit.table (List.ofFn fun j => encodeCircuit ((Γ a).question₂ j))) ∧
    Writes s (fun a => encodeCircuit (Γ a).accept) := by
  obtain ⟨hok, hr, hq1, hq2, ha1, ha2, ht1, ht2, hacc⟩ := hb.readGame_parts
  refine ⟨hr.same fun a => by dsimp only; cases readGame (bits a) <;> rfl,
    hq1.same fun a => by dsimp only; cases readGame (bits a) <;> rfl,
    hq2.same fun a => by dsimp only; cases readGame (bits a) <;> rfl,
    ha1.same fun a => by dsimp only; cases readGame (bits a) <;> rfl,
    ha2.same fun a => by dsimp only; cases readGame (bits a) <;> rfl,
    (Writes.branch hok ht1 (Writes.fixed s (BitEmit.table (List.ofFn fun i => encodeCircuit (dummyMixGame.question₁ i))))).eq
      fun a => opt_getD_branch _ dummyMixGame _,
    (Writes.branch hok ht2 (Writes.fixed s (BitEmit.table (List.ofFn fun j => encodeCircuit (dummyMixGame.question₂ j))))).eq
      fun a => opt_getD_branch _ dummyMixGame _,
    (Writes.branch hok hacc (Writes.fixed s (encodeCircuit dummyMixGame.accept))).eq
      fun a => opt_getD_branch _ dummyMixGame _⟩

theorem build_question_generator (tPoly bPoly : Polynomial Nat) (mipGen : Generator) (second : Bool) :
    ∃ G : Generator, ∀ (x : List Bool) (idx : Nat) (args : List Bool),
      args.length = tPoly.eval x.length + bPoly.eval x.length →
      let t := tPoly.eval x.length
      let kBits := args.take t
      let rBits := args.drop t
      let Γ := (readGame (mipGen.generate (frame x (kBits ++ [false, false])))).getD dummyMixGame
      G.generate (frame x (unary idx) ++ args) =
        [if idx < t then kBits[idx]?.getD false
         else if !second then
           if h : idx - t < Γ.q₁ then (Γ.question₁ ⟨idx - t, h⟩).eval (fun j => rBits[j.val]?.getD false) else false
         else
           if h : idx - t < Γ.q₂ then (Γ.question₂ ⟨idx - t, h⟩).eval (fun j => rBits[j.val]?.getD false) else false] := by
  obtain ⟨_, hx, htail⟩ := (Writes.input id).readFrame_parts
  have hidx := htail.readUnary_val
  have hargs := htail.readUnary_rest
  have ht := hx.length.eval tPoly
  have hk := hargs.take ht
  have hr := hargs.drop ht
  have hqw := (hk.append (Writes.fixed id [false, false]))
  have hgb := (hx.pair hqw).map ⟨mipGen, rfl⟩
  obtain ⟨hrG, hq1G, hq2G, _, _, ht1, ht2, _⟩ := readGame_decode_parts hgb
  have hqSel : Counts id (fun u =>
      let Γ := (readGame (mipGen.generate (frame (((readFrame u).map Prod.fst).getD [])
        (((((readUnary (((readFrame u).map Prod.snd).getD [])).map Prod.snd).getD []).take
          (tPoly.eval (((readFrame u).map Prod.fst).getD []).length)) ++ [false, false])))).getD dummyMixGame
      if !second then Γ.q₁ else Γ.q₂) := by
    cases second
    · exact hq1G
    · exact hq2G
  have htabSel : Writes id (fun u =>
      let Γ := (readGame (mipGen.generate (frame (((readFrame u).map Prod.fst).getD [])
        (((((readUnary (((readFrame u).map Prod.snd).getD [])).map Prod.snd).getD []).take
          (tPoly.eval (((readFrame u).map Prod.fst).getD []).length)) ++ [false, false])))).getD dummyMixGame
      BitEmit.table (if !second then List.ofFn fun i => encodeCircuit (Γ.question₁ i)
                     else List.ofFn fun j => encodeCircuit (Γ.question₂ j))) := by
    cases second
    · exact ht1
    · exact ht2
  have hj := hidx.sub ht
  have hlt := hidx.lt ht
  have hin := hj.lt hqSel
  have hrawC := htabSel.wordAt (hqSel.same fun u => by cases second <;> simp) hj
  have hconstF : Writes id (fun u => encodeCircuit (BooleanCircuit.constant _ false)) :=
    (((Writes.fixed id [true, false]).append hrG.unary).append (Writes.fixed id [false, false, false])).eq fun _ => rfl
  let Γu : List Bool → SuccinctTwoProverGame := fun u =>
    (readGame (mipGen.generate (frame (((readFrame u).map Prod.fst).getD [])
      (((((readUnary (((readFrame u).map Prod.snd).getD [])).map Prod.snd).getD []).take
        (tPoly.eval (((readFrame u).map Prod.fst).getD []).length)) ++ [false, false])))).getD dummyMixGame
  let idxu := fun u => ((readUnary (((readFrame u).map Prod.snd).getD [])).map Prod.fst).getD 0
  let tu := fun u => tPoly.eval (((readFrame u).map Prod.fst).getD []).length
  let Csel : ∀ u, BooleanCircuit (Γu u).r := fun u =>
    if !second then
      if h : idxu u - tu u < (Γu u).q₁ then (Γu u).question₁ ⟨idxu u - tu u, h⟩
      else BooleanCircuit.constant (Γu u).r false
    else
      if h : idxu u - tu u < (Γu u).q₂ then (Γu u).question₂ ⟨idxu u - tu u, h⟩
      else BooleanCircuit.constant (Γu u).r false
  have hCsel : Writes id (fun u => encodeCircuit (Csel u)) :=
    (Writes.branch hin hrawC hconstF).eq fun u => by
      dsimp only [Csel, Γu, idxu, tu, id_eq]
      cases second <;> simp only [Bool.not_false, Bool.not_true, ite_true]
      · by_cases h : idxu u - tu u < (Γu u).q₁ <;> simp [Γu, idxu, tu, h]
      · by_cases h : idxu u - tu u < (Γu u).q₂ <;> simp [Γu, idxu, tu, h]
  have hrIn : Writes id (fun u => List.ofFn fun j : Fin (Γu u).r =>
      (((((readUnary (((readFrame u).map Prod.snd).getD [])).map Prod.snd).getD []).drop (tu u))[j.val]?.getD false)) :=
    Writes.digits hrG _ ((hr.row _).bit (Counts.column id _))
  have hev := Tests.evalCircuit hrG hCsel hrIn
  have hkbit := hk.bit hidx
  have hbit := Tests.cond hlt hkbit (Tests.cond hin hev (Tests.fixed id false))
  obtain ⟨G, hG⟩ := hbit
  refine ⟨G, fun x idx args _ => ?_⟩
  refine (hG (frame x (unary idx) ++ args)).trans (congrArg (fun b => [b]) ?_)
  have hfr : readFrame (frame x (unary idx) ++ args) = some (x, unary idx ++ args) := by
    rw [show frame x (unary idx) ++ args = frame x (unary idx ++ args) from by simp [frame, List.append_assoc],
      readFrame_encode]
  have hru : readUnary (unary idx ++ args) = some (idx, args) := readUnary_encode _ _
  have hΓ : Γu (frame x (unary idx) ++ args) =
      (readGame (mipGen.generate (frame x (args.take (tPoly.eval x.length) ++ [false, false])))).getD dummyMixGame := by
    simp [Γu, hfr, hru]
  dsimp only [id_eq]
  simp only [hfr, Option.map_some, Option.getD_some, hru]
  by_cases h1 : idx < tPoly.eval x.length
  · simp [h1]
  · simp only [h1, decide_false, ite_false]
    have aux : ∀ (G0 : SuccinctTwoProverGame), G0 = Γu (frame x (unary idx) ++ args) →
        (decide (idx - tPoly.eval x.length < if !second then G0.q₁ else G0.q₂) &&
          (Csel (frame x (unary idx) ++ args)).eval
            (fun j => (args.drop (tu (frame x (unary idx) ++ args)))[j.val]?.getD false)) =
        if !second then
          if h : idx - tPoly.eval x.length < G0.q₁ then (G0.question₁ ⟨idx - tPoly.eval x.length, h⟩).eval
            (fun j => (args.drop (tPoly.eval x.length))[j.val]?.getD false) else false
        else
          if h : idx - tPoly.eval x.length < G0.q₂ then (G0.question₂ ⟨idx - tPoly.eval x.length, h⟩).eval
            (fun j => (args.drop (tPoly.eval x.length))[j.val]?.getD false) else false := by
      rintro _ rfl
      have hi' : idxu (frame x (unary idx) ++ args) = idx := by simp [idxu, hfr, hru]
      have ht' : tu (frame x (unary idx) ++ args) = tPoly.eval x.length := by simp [tu, hfr]
      dsimp only [Csel]; rw [hi', ht']
      cases second <;> simp only [Bool.not_false, Bool.not_true, ite_true]
      · by_cases h : idx - tPoly.eval x.length < (Γu (frame x (unary idx) ++ args)).q₁ <;> simp [h]
      · by_cases h : idx - tPoly.eval x.length < (Γu (frame x (unary idx) ++ args)).q₂ <;> simp [h]
    have hfin := aux _ hΓ.symm
    simpa [tu, hfr, hΓ] using hfin

theorem build_accept_generator (tPoly bPoly : Polynomial Nat) (mipGen : Generator) :
    ∃ G : Generator, ∀ (x : List Bool) (args : List Bool),
      let t := tPoly.eval x.length
      let B := bPoly.eval x.length
      let kBits := args.take t
      let rBits := (args.drop t).take B
      let a1Bits := (args.drop (t + B)).take B
      let a2Bits := args.drop (t + B + B)
      let Γ := (readGame (mipGen.generate (frame x (kBits ++ [false, false])))).getD dummyMixGame
      G.generate (frame x [] ++ args) =
        [Γ.accept.eval (join3
          (fun j => rBits[j.val]?.getD false)
          (fun i => a1Bits[i.val]?.getD false)
          (fun j => a2Bits[j.val]?.getD false))] := by
  obtain ⟨_, hx, hargs⟩ := (Writes.input id).readFrame_parts
  have ht := hx.length.eval tPoly
  have hB := hx.length.eval bPoly
  have hk := hargs.take ht
  have hr := (hargs.drop ht).take hB
  have ha1 := (hargs.drop (ht.add hB)).take hB
  have ha2 := hargs.drop ((ht.add hB).add hB)
  have hgb := (hx.pair (hk.append (Writes.fixed id [false, false]))).map ⟨mipGen, rfl⟩
  obtain ⟨hrG, _, _, ha1G, ha2G, _, _, hacc⟩ := readGame_decode_parts hgb
  let Γu : List Bool → SuccinctTwoProverGame := fun u =>
    (readGame (mipGen.generate (frame (((readFrame u).map Prod.fst).getD [])
      (((((readFrame u).map Prod.snd).getD []).take (tPoly.eval (((readFrame u).map Prod.fst).getD []).length)) ++
        [false, false])))).getD dummyMixGame
  have hin : Writes id (fun u => List.ofFn (join3
      (fun j : Fin (Γu u).r => (((((readFrame u).map Prod.snd).getD []).drop
        (tPoly.eval (((readFrame u).map Prod.fst).getD []).length)).take
        (bPoly.eval (((readFrame u).map Prod.fst).getD []).length))[j.val]?.getD false)
      (fun i : Fin (Γu u).a₁ => (((((readFrame u).map Prod.snd).getD []).drop
        (tPoly.eval (((readFrame u).map Prod.fst).getD []).length +
          bPoly.eval (((readFrame u).map Prod.fst).getD []).length)).take
        (bPoly.eval (((readFrame u).map Prod.fst).getD []).length))[i.val]?.getD false)
      (fun j : Fin (Γu u).a₂ => ((((readFrame u).map Prod.snd).getD []).drop
        (tPoly.eval (((readFrame u).map Prod.fst).getD []).length +
          bPoly.eval (((readFrame u).map Prod.fst).getD []).length +
          bPoly.eval (((readFrame u).map Prod.fst).getD []).length))[j.val]?.getD false))) := by
    let m := fun u => (Γu u).r + (Γu u).a₁ + (Γu u).a₂
    apply Writes.digits ((hrG.add ha1G).add ha2G)
    have hidx := Counts.column id m
    have hrR := hrG.row m; have ha1R := ha1G.row m
    have b0 := (hr.row m).bit hidx
    have b1 := (ha1.row m).bit (hidx.sub hrR)
    have b2 := (ha2.row m).bit (hidx.sub (hrR.add ha1R))
    exact (Tests.cond (hidx.lt hrR) b0 (Tests.cond (hidx.lt (hrR.add ha1R)) b1 b2)).same fun z => by
      unfold join3
      by_cases h1 : z.2.val < (Γu z.1).r <;> simp [h1, Γu, id_eq]
  obtain ⟨G, hG⟩ := Tests.evalCircuit ((hrG.add ha1G).add ha2G) hacc hin
  refine ⟨G, fun x args => ?_⟩
  refine (hG (frame x [] ++ args)).trans (congrArg (fun b => [b]) ?_)
  have hfr : readFrame (frame x [] ++ args) = some (x, args) := by
    rw [show frame x [] ++ args = frame x args from by simp [frame, List.append_assoc], readFrame_encode]
  have aux : ∀ (p : Option (List Bool × List Bool)), p = some (x, args) →
      let Γ := (readGame (mipGen.generate (frame ((p.map Prod.fst).getD [])
        (((p.map Prod.snd).getD []).take (tPoly.eval ((p.map Prod.fst).getD []).length) ++ [false, false])))).getD dummyMixGame
      Γ.accept.eval (join3
        (fun j => ((((p.map Prod.snd).getD []).drop (tPoly.eval ((p.map Prod.fst).getD []).length)).take
          (bPoly.eval ((p.map Prod.fst).getD []).length))[j.val]?.getD false)
        (fun i => ((((p.map Prod.snd).getD []).drop (tPoly.eval ((p.map Prod.fst).getD []).length +
          bPoly.eval ((p.map Prod.fst).getD []).length)).take
          (bPoly.eval ((p.map Prod.fst).getD []).length))[i.val]?.getD false)
        (fun j => (((p.map Prod.snd).getD []).drop (tPoly.eval ((p.map Prod.fst).getD []).length +
          bPoly.eval ((p.map Prod.fst).getD []).length +
          bPoly.eval ((p.map Prod.fst).getD []).length))[j.val]?.getD false)) =
      let Γ0 := (readGame (mipGen.generate (frame x (args.take (tPoly.eval x.length) ++ [false, false])))).getD dummyMixGame
      Γ0.accept.eval (join3
        (fun j => ((args.drop (tPoly.eval x.length)).take (bPoly.eval x.length))[j.val]?.getD false)
        (fun i => ((args.drop (tPoly.eval x.length + bPoly.eval x.length)).take (bPoly.eval x.length))[i.val]?.getD false)
        (fun j => (args.drop (tPoly.eval x.length + bPoly.eval x.length + bPoly.eval x.length))[j.val]?.getD false)) := by
    rintro _ rfl; rfl
  exact aux _ hfr

private theorem list_sum_le_card_mul {n : Nat} (f : Fin n → Nat) (M : Nat) (h : ∀ i, f i ≤ M) :
    ((List.finRange n).map f).sum ≤ n * M := by
  have : ∀ (l : List (Fin n)), (l.map f).sum ≤ l.length * M := fun l => by
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; have := h a; omega
  simpa using this (List.finRange n)

/-- Uniform polynomial-time `MIP(2,1)` public-threshold mixture protocol (R4).
Compiles any `UniformMIP H` into a single uniform polynomial-size succinct game `J x` whose
exact optimal acceptance count divides by `2 ^ B(|x|)` to `V + 1` whenever `H(x, k) ↔ k ≤ V`. -/
theorem r4_uniform_mip_mixture (tPoly : Polynomial Nat) {H : List Bool → Prop}
    (mip : UniformMIP H) :
    ∃ (J : List Bool → SuccinctTwoProverGame) (bPoly sPoly : Polynomial Nat),
      (∀ x, (J x).r = tPoly.eval x.length + bPoly.eval x.length ∧
            (J x).q₁ = tPoly.eval x.length + bPoly.eval x.length ∧
            (J x).q₂ = tPoly.eval x.length + bPoly.eval x.length ∧
            (J x).a₁ = bPoly.eval x.length ∧
            (J x).a₂ = bPoly.eval x.length ∧
            (J x).size ≤ sPoly.eval x.length) ∧
      Computes (fun x => encodeGame (J x)) ∧
      (∀ (x : List Bool) (V : Nat), V < 2 ^ tPoly.eval x.length →
        (∀ k : Transcript (tPoly.eval x.length),
          H (thresholdQueryWord (tPoly.eval x.length) x k) ↔ binaryValue k ≤ V) →
        (J x).optCount / 2 ^ bPoly.eval x.length = V + 1) := by
  let ℓPoly : Polynomial Nat := C 2 * X + tPoly + C 3
  let bPoly : Polynomial Nat := (BitMachineCompose.sizeBound (RawSATBatch.timedGenerator mip.gen)).comp ℓPoly
  obtain ⟨Gq1, hGq1⟩ := build_question_generator tPoly bPoly mip.gen false
  obtain ⟨Gq2, hGq2⟩ := build_question_generator tPoly bPoly mip.gen true
  obtain ⟨Gacc, hGacc⟩ := build_accept_generator tPoly bPoly mip.gen
  obtain ⟨Cq1, P1, hP1, hCq1, hWq1⟩ := RankPlanCircuit.generator_bool_circuit_family Gq1
  obtain ⟨Cq2, P2, hP2, hCq2, hWq2⟩ := RankPlanCircuit.generator_bool_circuit_family Gq2
  obtain ⟨Cacc, P3, hP3, hCacc, hWacc⟩ := RankPlanCircuit.generator_bool_circuit_family Gacc
  let J : List Bool → SuccinctTwoProverGame := fun x =>
    let t := tPoly.eval x.length
    let B := bPoly.eval x.length
    { r := t + B, q₁ := t + B, q₂ := t + B, a₁ := B, a₂ := B
      question₁ := fun i => Cq1 (frame x (unary i.val)) (t + B)
      question₂ := fun j => Cq2 (frame x (unary j.val)) (t + B)
      accept := Cacc (frame x []) ((t + B) + B + B) }
  let argP : Polynomial Nat := C 2 * X + C 3 * tPoly + C 3 * bPoly + C 3
  let sPoly : Polynomial Nat := C 2 * ((tPoly + bPoly) * P1.comp argP + (tPoly + bPoly) * P2.comp argP + P3.comp argP)
  refine ⟨J, bPoly, sPoly, ?_, ?_, ?_⟩
  · intro x
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    set t := tPoly.eval x.length with ht_def; set B := bPoly.eval x.length with hB_def
    have ha : ∀ i : Fin (t + B), (frame x (unary i.val)).length + (t + B) ≤ argP.eval x.length := fun i => by
      simp only [frame, List.length_append, unary_length, argP, eval_add, eval_mul, eval_C, eval_X, t, B]; omega
    have ha3 : (frame x []).length + ((t + B) + B + B) ≤ argP.eval x.length := by
      simp only [frame, List.length_append, unary_length, List.length_nil, argP, eval_add, eval_mul, eval_C, eval_X, t, B]; omega
    have hg1 := list_sum_le_card_mul (fun i : Fin (t + B) => ((J x).question₁ i).gateCount) (P1.eval (argP.eval x.length))
      fun i => (hP1 _ _).1.trans (poly_eval_mono P1 (ha i))
    have hg2 := list_sum_le_card_mul (fun i : Fin (t + B) => ((J x).question₂ i).gateCount) (P2.eval (argP.eval x.length))
      fun i => (hP2 _ _).1.trans (poly_eval_mono P2 (ha i))
    have hga := (hP3 _ _).1.trans (poly_eval_mono P3 ha3)
    have hf1 := list_sum_le_card_mul (fun i : Fin (t + B) => ((J x).question₁ i).formulaNodes) (P1.eval (argP.eval x.length))
      fun i => (hP1 _ _).2.1.trans (poly_eval_mono P1 (ha i))
    have hf2 := list_sum_le_card_mul (fun i : Fin (t + B) => ((J x).question₂ i).formulaNodes) (P2.eval (argP.eval x.length))
      fun i => (hP2 _ _).2.1.trans (poly_eval_mono P2 (ha i))
    have hfa := (hP3 _ _).2.1.trans (poly_eval_mono P3 ha3)
    simp only [SuccinctTwoProverGame.size, SuccinctTwoProverGame.totalGates, SuccinctTwoProverGame.totalFormulaNodes,
      sPoly, eval_add, eval_mul, eval_C, Polynomial.eval_comp, ← ht_def, ← hB_def] at *
    have hg1' : ((List.finRange (J x).q₁).map fun i => ((J x).question₁ i).gateCount).sum ≤ (t + B) * P1.eval (argP.eval x.length) := hg1
    have hg2' : ((List.finRange (J x).q₂).map fun j => ((J x).question₂ j).gateCount).sum ≤ (t + B) * P2.eval (argP.eval x.length) := hg2
    have hga' : (J x).accept.gateCount ≤ P3.eval (argP.eval x.length) := hga
    have hf1' : ((List.finRange (J x).q₁).map fun i => ((J x).question₁ i).formulaNodes).sum ≤ (t + B) * P1.eval (argP.eval x.length) := hf1
    have hf2' : ((List.finRange (J x).q₂).map fun j => ((J x).question₂ j).formulaNodes).sum ≤ (t + B) * P2.eval (argP.eval x.length) := hf2
    have hfa' : (J x).accept.formulaNodes ≤ P3.eval (argP.eval x.length) := hfa
    omega
  · apply Writes.computes
    have hx := Writes.input id
    have ht := hx.length.eval tPoly
    have hB := hx.length.eval bPoly
    have htb := ht.add hB
    have hfix1 : Writes (rowInput id (fun x => tPoly.eval x.length + bPoly.eval x.length))
        (fun z => frame z.1 (unary z.2.val)) := (hx.row _).pair (Counts.column id _).unary
    have hq1Tab := Writes.tableFn htb (fun x i => encodeCircuit ((J x).question₁ i)) (hWq1 hfix1 (htb.row _))
    have hq2Tab := Writes.tableFn htb (fun x j => encodeCircuit ((J x).question₂ j)) (hWq2 hfix1 (htb.row _))
    have haccC := hWacc (hx.pair (Writes.fixed id [])) ((htb.add hB).add hB)
    exact (((((((htb.unary.append htb.unary).append htb.unary).append hB.unary).append hB.unary).append hq1Tab).append hq2Tab).append haccC).eq
      fun x => rfl
  · intro x V hV hH
    set t := tPoly.eval x.length with ht_def; set B := bPoly.eval x.length with hB_def
    have hℓ : ∀ k : Transcript t, (thresholdQueryWord t x k).length = ℓPoly.eval x.length := fun k => by
      simp only [thresholdQueryWord, frame, List.length_append, unary_length, List.length_ofFn,
        List.length_cons, List.length_nil, ℓPoly, eval_add, eval_mul, eval_C, eval_X, t]; omega
    let Γof : Transcript t → SuccinctTwoProverGame := fun k =>
      (readGame (mip.gen.generate (thresholdQueryWord t x k))).getD dummyMixGame
    have hΓ_ok : ∀ k : Transcript t,
        (Γof k).r ≤ B ∧ (Γof k).q₁ ≤ B ∧ (Γof k).q₂ ≤ B ∧ (Γof k).a₁ ≤ B ∧ (Γof k).a₂ ≤ B ∧
        (H (thresholdQueryWord t x k) → (Γof k).optCount = 2 ^ (Γof k).r) ∧
        (¬ H (thresholdQueryWord t x k) → 2 ^ ℓPoly.eval x.length * (Γof k).optCount < 2 ^ (Γof k).r) := by
      intro k
      obtain ⟨Γ, hgen, hyes, hno⟩ := mip.decoded (thresholdQueryWord t x k)
      have heq : Γof k = Γ := by simp [Γof, hgen, readGame_encode]
      rw [heq]
      have hlen : (encodeGame Γ).length ≤ B := by
        rw [← hgen]; dsimp only [B, bPoly]; rw [Polynomial.eval_comp, ← hℓ k]
        exact BitMachineCompose.output_length (RawSATBatch.timedGenerator mip.gen) (thresholdQueryWord t x k)
      have hdims := game_dims_le_encode Γ
      refine ⟨by omega, by omega, by omega, by omega, by omega,
        fun hy => Γ.optCount_unique Γ.optCount_spec (hyes hy),
        fun hn => by rw [← hℓ k]; exact hno hn Γ.optCount Γ.optCount_spec⟩
    let pg : Transcript t → TwoProverGame (Transcript B) (Transcript B) (Transcript B) (Transcript B) (Transcript B) :=
      fun k => padGame (Γof k) B
    have hpg_opt : ∀ k, (pg k).OptimalCount ((Γof k).optCount * 2 ^ (B - (Γof k).r)) := fun k => by
      obtain ⟨h1, h2, h3, h4, h5, _⟩ := hΓ_ok k
      exact padGame_optimal (Γof k) B h1 h2 h3 h4 h5
    have hmix := TwoProverGame.public_mix_count pg _ hpg_opt
    let eS := (finEquivTr (t + B)).trans (splitTrEquiv t B)
    let eQ := splitTrEquiv t B
    have hJ_opt : (J x).OptimalCount (∑ k : Transcript t, (Γof k).optCount * 2 ^ (B - (Γof k).r)) := by
      refine acceptedCount_equiv (TwoProverGame.publicMix pg) (J x).toGame
        eS eQ eQ (.refl _) (.refl _) ?_ ?_ ?_ hmix
      · intro s; ext i
        · have hev := (hCq1 (frame x (unary i.val)) (t + B) (binaryTranscript (t + B) s.val) _
            (hGq1 x i.val (List.ofFn (binaryTranscript (t + B) s.val)) List.length_ofFn)).1
          rw [← ht_def] at hev
          change (Cq1 (frame x (unary i.val)) (t + B)).eval (binaryTranscript (t + B) s.val) = _
          rw [hev]; simp [TwoProverGame.publicMix, eS, finEquivTr, splitTrEquiv, i.isLt]
        · have hev := (hCq1 (frame x (unary (t + i.val))) (t + B) (binaryTranscript (t + B) s.val) _
            (hGq1 x (t + i.val) (List.ofFn (binaryTranscript (t + B) s.val)) List.length_ofFn)).1
          rw [← ht_def] at hev
          have htk : (List.ofFn (binaryTranscript (t + B) s.val)).take t = List.ofFn (eS s).1 := by
            apply List.ext_getElem <;> simp [eS, finEquivTr, splitTrEquiv]
          have hdr : ∀ (j : Nat), ((List.ofFn (binaryTranscript (t + B) s.val)).drop t)[j]?.getD false =
              if hj : j < B then (eS s).2 ⟨j, hj⟩ else false := fun j => by
            by_cases hj : j < B <;> simp [hj, eS, finEquivTr, splitTrEquiv]
          change (Cq1 (frame x (unary (t + i.val))) (t + B)).eval (binaryTranscript (t + B) s.val) = _
          rw [hev]; simp only [TwoProverGame.publicMix, show ¬ t + i.val < t by omega, ite_false,
            Nat.add_sub_cancel_left, Bool.not_false, ite_true, pg, padGame, thresholdQueryWord, Γof]
          generalize (List.ofFn (binaryTranscript (t + B) s.val)).take t = kv at htk ⊢
          subst htk
          by_cases hq : i.val < ((readGame (mip.gen.generate (frame x (List.ofFn (eS s).1 ++ [false, false])))).getD dummyMixGame).q₁
          · simp only [hq, dite_true]; congr 1; funext j; exact hdr j.val
          · simp [hq]
      · intro s; ext i
        · have hev := (hCq2 (frame x (unary i.val)) (t + B) (binaryTranscript (t + B) s.val) _
            (hGq2 x i.val (List.ofFn (binaryTranscript (t + B) s.val)) List.length_ofFn)).1
          rw [← ht_def] at hev
          change (Cq2 (frame x (unary i.val)) (t + B)).eval (binaryTranscript (t + B) s.val) = _
          rw [hev]; simp [TwoProverGame.publicMix, eS, finEquivTr, splitTrEquiv, i.isLt]
        · have hev := (hCq2 (frame x (unary (t + i.val))) (t + B) (binaryTranscript (t + B) s.val) _
            (hGq2 x (t + i.val) (List.ofFn (binaryTranscript (t + B) s.val)) List.length_ofFn)).1
          rw [← ht_def] at hev
          have htk : (List.ofFn (binaryTranscript (t + B) s.val)).take t = List.ofFn (eS s).1 := by
            apply List.ext_getElem <;> simp [eS, finEquivTr, splitTrEquiv]
          have hdr : ∀ (j : Nat), ((List.ofFn (binaryTranscript (t + B) s.val)).drop t)[j]?.getD false =
              if hj : j < B then (eS s).2 ⟨j, hj⟩ else false := fun j => by
            by_cases hj : j < B <;> simp [hj, eS, finEquivTr, splitTrEquiv]
          change (Cq2 (frame x (unary (t + i.val))) (t + B)).eval (binaryTranscript (t + B) s.val) = _
          rw [hev]; simp only [TwoProverGame.publicMix, show ¬ t + i.val < t by omega, ite_false,
            Nat.add_sub_cancel_left, Bool.not_true, Bool.false_eq_true, pg, padGame, thresholdQueryWord, Γof]
          generalize (List.ofFn (binaryTranscript (t + B) s.val)).take t = kv at htk ⊢
          subst htk
          by_cases hq : i.val < ((readGame (mip.gen.generate (frame x (List.ofFn (eS s).1 ++ [false, false])))).getD dummyMixGame).q₂
          · simp only [hq, dite_true]; congr 1; funext j; exact hdr j.val
          · simp [hq]
      · intro s y1 y2
        let full : Transcript (t + B + B + B) := join3 (binaryTranscript (t + B) s.val) y1 y2
        have hev := (hCacc (frame x []) ((t + B) + B + B) full _ (hGacc x (List.ofFn full))).1
        rw [← ht_def, ← hB_def] at hev
        have htk : (List.ofFn full).take t = List.ofFn (eS s).1 := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi _; simp only [List.getElem_take, List.getElem_ofFn, full, join3, eS, finEquivTr,
              Equiv.trans_apply, splitTrEquiv, Equiv.coe_fn_mk]
            simp [show i < t + B by simp at hi; omega]
        have hrBit : ∀ j : Nat, (((List.ofFn full).drop t).take B)[j]?.getD false =
            if hj : j < B then (eS s).2 ⟨j, hj⟩ else false := fun j => by
          by_cases hj : j < B
          · simp only [hj, dite_true, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_ofFn,
              show t + j < t + B + B + B by omega, Option.getD_some, full, join3,
              show t + j < t + B by omega, eS, finEquivTr, Equiv.trans_apply, splitTrEquiv, Equiv.coe_fn_mk]
          · simp [hj]
        have ha1Bit : ∀ j : Nat, (((List.ofFn full).drop (t + B)).take B)[j]?.getD false =
            if hj : j < B then y1 ⟨j, hj⟩ else false := fun j => by
          by_cases hj : j < B
          · simp only [hj, dite_true, dite_false, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_ofFn,
              show t + B + j < t + B + B + B by omega, Option.getD_some, full, join3,
              show ¬ t + B + j < t + B by omega, show t + B + j < t + B + B by omega, Nat.add_sub_cancel_left]
          · simp [hj]
        have ha2Bit : ∀ j : Nat, ((List.ofFn full).drop (t + B + B))[j]?.getD false =
            if hj : j < B then y2 ⟨j, hj⟩ else false := fun j => by
          by_cases hj : j < B
          · simp only [hj, dite_true, dite_false, List.getElem?_drop, List.getElem?_ofFn,
              show t + B + B + j < t + B + B + B by omega, Option.getD_some, full, join3,
              show ¬ t + B + B + j < t + B by omega, show ¬ t + B + B + j < t + B + B by omega, Nat.add_sub_cancel_left]
          · simp [hj]
        change (Cacc (frame x []) (t + B + B + B)).eval full = _
        rw [hev]; simp only [TwoProverGame.publicMix, pg, padGame, thresholdQueryWord, Γof]
        generalize (List.ofFn full).take t = kv at htk ⊢
        subst htk
        congr 1; funext u; unfold join3
        split
        · exact hrBit _
        · split
          · exact ha1Bit _
          · exact ha2Bit _
    rw [(J x).optCount_unique (J x).optCount_spec hJ_opt]
    let cnt : Fin (2 ^ t) → Nat := fun k => (Γof (binaryTranscript t k.val)).optCount *
      2 ^ (B - (Γof (binaryTranscript t k.val)).r)
    have hsum : (∑ k : Transcript t, (Γof k).optCount * 2 ^ (B - (Γof k).r)) = ∑ k : Fin (2 ^ t), cnt k :=
      (Fintype.sum_equiv (finEquivTr t) cnt _ fun _ => rfl).symm
    rw [hsum]
    have hsplit : (∑ k : Fin (2 ^ t), cnt k) =
        (∑ k : Fin (2 ^ t), if k.val ≤ V then cnt k else 0) +
        (∑ k : Fin (2 ^ t), if V < k.val then cnt k else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by by_cases hk : k.val ≤ V <;> [simp [hk, show ¬ V < k.val by omega]; simp [hk, show V < k.val by omega]]
    have hgood : (∑ k : Fin (2 ^ t), if k.val ≤ V then cnt k else 0) = (V + 1) * 2 ^ B := by
      have h1 : ∀ k : Fin (2 ^ t), (if k.val ≤ V then cnt k else 0) = if k.val < V + 1 then 2 ^ B else 0 := by
        intro k; by_cases hk : k.val ≤ V
        · simp only [hk, ite_true, show k.val < V + 1 by omega, cnt]
          obtain ⟨hr, _, _, _, _, hyes, _⟩ := hΓ_ok (binaryTranscript t k.val)
          have hHk := (hH (binaryTranscript t k.val)).mpr (by rw [binaryValue_encode, Nat.mod_eq_of_lt k.isLt]; exact hk)
          rw [hyes hHk, ← Nat.pow_add, Nat.add_sub_of_le hr]
        · simp [hk, show ¬ k.val < V + 1 by omega]
      rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter fun k : Fin (2 ^ t) => k.val < V + 1).card = V + 1 := by
        have := Finset.card_bij (s := (Finset.univ : Finset (Fin (V + 1))))
          (t := Finset.univ.filter fun k : Fin (2 ^ t) => k.val < V + 1)
          (fun i _ => (⟨i.val, by omega⟩ : Fin (2 ^ t)))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun i _ j _ h => Fin.ext (Fin.mk.inj h))
          (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simpa using this.symm
      rw [hcard]
    have hbad : (∑ k : Fin (2 ^ t), if V < k.val then cnt k else 0) < 2 ^ B := by
      have hterm : ∀ k : Fin (2 ^ t), 2 ^ (t + 2) * (if V < k.val then cnt k else 0) ≤ 2 ^ B := by
        intro k; by_cases hk : V < k.val
        · simp only [hk, ite_true, cnt]
          obtain ⟨hr, _, _, _, _, _, hno⟩ := hΓ_ok (binaryTranscript t k.val)
          have hHn : ¬ H (thresholdQueryWord t x (binaryTranscript t k.val)) := fun hy => by
            have := (hH _).mp hy; rw [binaryValue_encode, Nat.mod_eq_of_lt k.isLt] at this; omega
          have hlt := hno hHn
          have hℓ_ge : t + 2 ≤ ℓPoly.eval x.length := by
            simp only [ℓPoly, eval_add, eval_mul, eval_C, eval_X, t]; omega
          have h1 : 2 ^ (t + 2) * (Γof (binaryTranscript t k.val)).optCount ≤ 2 ^ (Γof (binaryTranscript t k.val)).r :=
            ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hℓ_ge)).trans hlt.le)
          calc 2 ^ (t + 2) * ((Γof (binaryTranscript t k.val)).optCount * 2 ^ (B - (Γof (binaryTranscript t k.val)).r))
              = (2 ^ (t + 2) * (Γof (binaryTranscript t k.val)).optCount) * 2 ^ (B - (Γof (binaryTranscript t k.val)).r) := (Nat.mul_assoc ..).symm
            _ ≤ 2 ^ (Γof (binaryTranscript t k.val)).r * 2 ^ (B - (Γof (binaryTranscript t k.val)).r) := Nat.mul_le_mul_right _ h1
            _ = 2 ^ B := by rw [← Nat.pow_add, Nat.add_sub_of_le hr]
        · simp [hk]
      have htot := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
      have hp : 2 ^ (t + 2) = 2 ^ t * 4 := by rw [Nat.pow_add]
      rw [hp, Nat.mul_assoc] at htot
      have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
      have h4 : 4 * (∑ k : Fin (2 ^ t), if V < k.val then cnt k else 0) ≤ 2 ^ B := Nat.le_of_mul_le_mul_left htot hpos
      have hBpos : 0 < 2 ^ B := Nat.two_pow_pos B
      omega
    rw [hsplit, hgood, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos B), Nat.div_eq_of_lt hbad, Nat.add_zero]

end NPOracle.ReverseGame
