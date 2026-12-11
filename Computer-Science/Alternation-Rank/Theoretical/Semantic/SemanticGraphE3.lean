import Theoretical.Semantic.SemanticGraphE2
import Paper.CompleteNegative
import Theoretical.Machines.BitOracle.BitOracleReplaceTime
import Theoretical.Hierarchy.Toda.TodaRewire
import Theoretical.Hierarchy.Toda.TodaEmit

/-! E3: QBF-controlled exponential structural gap for full-history semantic graphs
(`A(G_min, g) = 1` vs `≥ 2^k - 1`, and `W(G_min) = q` vs `≥ 2^k - 1`), and
inapproximability barriers showing that sound polynomial-factor approximation in
`P`, `P^NP`, `BPP`, or `BPP^NP` collapses `Π₂ᴾ` into the corresponding class. -/

namespace NPOracle.SemanticGraph

open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution CertificateVerifier
open TodaExistential.Timed TodaExistential.Emit

/-! ### 1. Exact exponential gap for `gapSystem` -/

theorem emptySigns_canonicalWeight (q : Nat) :
    canonicalWeight (emptySigns q).graph = q := by
  have hw : ∀ i : Fin q, nodeWeight (emptySigns q).graph i = 1 := by
    intro i
    rw [nodeWeight_equation]
    have hz : (fun j : Fin q => indicator (Derived (emptySigns q).graph i j)
        (nodeWeight (emptySigns q).graph j)) = fun _ => 0 := by
      funext j
      apply indicator_false
      rintro ⟨_, _, hneg, _⟩
      exact Bool.noConfusion hneg
    rw [hz, total_zero]
  unfold canonicalWeight
  rw [show nodeWeight (emptySigns q).graph = fun _ => 1 from funext hw, total_const, Nat.mul_one]

theorem emptySigns_globalRank_lastBit {q : Nat} (hq : 1 ≤ q) :
    globalRank (emptySigns q).graph RawSystem.lastBit = 1 := by
  have htop : Respects (emptySigns q).graph (topSystem q) := fun _ _ _ _ _ => trivial
  apply globalRank_eq_of_isRank
  constructor
  · apply (rank_certificate _ _ _ htop 1).mpr
    let v : Fin 2 → Transcript q := Fin.cases (zeroTranscript q) (fun _ _ => true)
    refine ⟨v, rfl, ?_, ?_, fun _ _ _ _ => trivial⟩
    · intro j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst j
      change RawSystem.lastBit (zeroTranscript q) ≠ RawSystem.lastBit (fun _ => true)
      simp [RawSystem.lastBit, show 0 < q by omega, zeroTranscript]
    · intro a b hab i hi _
      have ha : a = 0 := Fin.ext (by change a.val = 0; have := b.isLt; change a.val < b.val at hab; omega)
      subst ha; cases hi
  · intro r hr
    obtain ⟨v, h0, ha, hc, _⟩ := (rank_certificate _ _ _ htop r).mp hr
    by_contra hgt
    have hr2 : 2 ≤ r := by omega
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    let last : Fin q := ⟨q - 1, by omega⟩
    have hf0 : v i0.castSucc last = false := by
      have : i0.castSucc = 0 := Fin.ext rfl
      rw [this, h0]; rfl
    have ht1 : v i0.succ last = true := by
      have hn := ha i0
      simp only [RawSystem.lastBit, show 0 < q by omega, ↓reduceDIte] at hn
      rw [hf0] at hn
      cases hv : v i0.succ last with
      | false => exact (hn hv.symm).elim
      | true => rfl
    have heq : i0.succ = i1.castSucc := Fin.ext rfl
    have ht2 : v i1.succ last = true := by
      apply hc i1.castSucc i1.succ (Nat.lt_succ_self _) last (heq ▸ ht1)
      intro j; exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    have hn1 := ha i1
    simp only [RawSystem.lastBit, show 0 < q by omega, ↓reduceDIte] at hn1
    exact hn1 ((heq ▸ ht1).trans ht2.symm)

theorem gapSystem_true_case {n k : Nat} {E : Transcript n → Prop} (hE : ∀ x, E x) :
    minSignGraph (gapSystem k E) = (emptySigns (n + k)).graph ∧
    canonicalWeight (minSignGraph (gapSystem k E)) = n + k ∧
    (1 ≤ k → globalRank (minSignGraph (gapSystem k E)) RawSystem.lastBit = 1) := by
  have hall : ∀ i p, gapSystem k E i p := by
    intro i p; unfold gapSystem; split_ifs; exact Or.inl (hE _)
  have hresp : Respects (emptySigns (n + k)).graph (gapSystem k E) :=
    fun i _ _ _ _ => hall i _
  have hsub : SubDAG (minSignGraph (gapSystem k E)) (emptySigns (n + k)).graph :=
    minSignGraph_le hresp
  have hempty : minSignGraph (gapSystem k E) = (emptySigns (n + k)).graph := by
    apply subDAG_antisymm hsub
    exact ⟨fun _ _ h => (Bool.false_ne_true h).elim, fun _ _ h => (Bool.false_ne_true h).elim⟩
  refine ⟨hempty, ?_, fun hk => ?_⟩
  · rw [hempty, emptySigns_canonicalWeight]
  · rw [hempty, emptySigns_globalRank_lastBit (by omega)]

/-- Any graph containing all negative edges on the `k` data vertices `n .. n + k - 1`
has `canonicalWeight ≥ 2 ^ k - 1` and (for `k ≥ 1`) `globalRank ≥ 2 ^ k - 1`. -/
theorem allDataNeg_bounds {n k : Nat} {G : SignedDAG (n + k)}
    (hneg : ∀ (i j : Fin k) (h : j.val < i.val), G.neg ⟨n + i.val, by omega⟩ ⟨n + j.val, by dsimp; omega⟩) :
    2 ^ k - 1 ≤ canonicalWeight G ∧ (1 ≤ k → 2 ^ k - 1 ≤ globalRank G RawSystem.lastBit) := by
  have hgeom : ∀ m : Nat, (∑ s : Fin m, 2 ^ s.val) = 2 ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.pow_succ]
      have := Nat.one_le_two_pow (n := m); omega
  constructor
  · have hwt : ∀ t : Nat, (ht : t < k) → 2 ^ t ≤ nodeWeight G ⟨n + (k - 1 - t), by omega⟩ := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht
        rw [nodeWeight_equation G ⟨n + (k - 1 - t), by omega⟩]
        let lower (s : Fin t) : Nat := nodeWeight G ⟨n + (k - 1 - s.val), by have := s.isLt; omega⟩
        have hsum_le : ∑ s : Fin t, lower s ≤
            total (fun j : Fin (n + k) => indicator (Derived G ⟨n + (k - 1 - t), by omega⟩ j) (nodeWeight G j)) := by
          unfold total
          rw [← Fin.sum_univ_def]
          let emb : Fin t ↪ Fin (n + k) :=
            ⟨fun s => ⟨n + (k - 1 - s.val), by have := s.isLt; omega⟩, fun a b e => by
              have := congrArg Fin.val e; dsimp at this; exact Fin.ext (by omega)⟩
          have h1 : (∑ s : Fin t, lower s) ≤
              ∑ s : Fin t, indicator (Derived G ⟨n + (k - 1 - t), by omega⟩ (emb s)) (nodeWeight G (emb s)) := by
            apply Finset.sum_le_sum; intro s _
            have hd : Derived G ⟨n + (k - 1 - t), by omega⟩ (emb s) :=
              ⟨emb s, by have hev : (emb s).val = n + (k - 1 - s.val) := rfl; have := s.isLt; dsimp only; omega,
                hneg ⟨k - 1 - s.val, by have := s.isLt; omega⟩ ⟨k - 1 - t, by omega⟩ (by have := s.isLt; dsimp; omega), .nil _⟩
            rw [indicator_true hd]
            exact le_rfl
          exact h1.trans ((Finset.sum_map Finset.univ emb (fun j =>
            indicator (Derived G ⟨n + (k - 1 - t), by omega⟩ j) (nodeWeight G j))).symm ▸
            Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        have hpow : 2 ^ t - 1 ≤ ∑ s : Fin t, lower s := by
          rw [← hgeom t]
          exact Finset.sum_le_sum fun s _ => ih s.val s.isLt (s.isLt.trans ht)
        have := Nat.one_le_two_pow (n := t)
        omega
    have hpow : 2 ^ k - 1 ≤ ∑ t : Fin k, nodeWeight G ⟨n + (k - 1 - t.val), by omega⟩ := by
      rw [← hgeom k]
      exact Finset.sum_le_sum fun t _ => hwt t.val t.isLt
    refine hpow.trans ?_
    unfold canonicalWeight total
    rw [← Fin.sum_univ_def]
    let emb : Fin k ↪ Fin (n + k) :=
      ⟨fun t => ⟨n + (k - 1 - t.val), by omega⟩, fun a b e => by
        have := congrArg Fin.val e; dsimp at this; exact Fin.ext (by omega)⟩
    exact (Finset.sum_map Finset.univ emb (nodeWeight G)).symm ▸
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro hk
    have htop : Respects G (topSystem (n + k)) := fun _ _ _ _ _ => trivial
    apply (globalRank_spec G RawSystem.lastBit).2
    apply (rank_certificate G RawSystem.lastBit (topSystem (n + k)) htop (2 ^ k - 1)).mpr
    let v (a : Fin ((2 ^ k - 1) + 1)) : Transcript (n + k) :=
      fun idx => if h : idx.val < n then false else binaryTranscript k a.val ⟨idx.val - n, by omega⟩
    refine ⟨v, ?_, ?_, ?_, fun _ _ _ _ => trivial⟩
    · funext idx; dsimp [v]; split_ifs
      · rfl
      · simp [binaryTranscript_zero, zeroTranscript]
    · intro j
      have hpos : 0 < n + k := by omega
      have hlast (m : Nat) : binaryTranscript k m ⟨n + k - 1 - n, by omega⟩ = decide (m % 2 = 1) := by
        cases k with
        | zero => omega
        | succ d =>
          have : (⟨n + (d + 1) - 1 - n, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
          rw [this, binaryTranscript_last]
      simp only [RawSystem.lastBit, hpos, ↓reduceDIte, v, show ¬ (n + k - 1 < n) by omega, hlast]
      intro e; have := decide_eq_decide.mp e; simp at this; omega
    · intro a b hab idx ha hle
      dsimp only [v] at ha ⊢
      by_cases hn : idx.val < n
      · simp [hn] at ha
      · simp only [hn, ↓reduceDIte] at ha ⊢
        have hcomp : Compatible (CompleteNegative k) (binaryTranscript k a.val) (binaryTranscript k b.val) := by
          apply (complete_negative_compatible _ _).mpr
          have hp := Nat.one_le_two_pow (n := k)
          rw [binaryValue_encode, binaryValue_encode,
            Nat.mod_eq_of_lt (by have := a.isLt; omega),
            Nat.mod_eq_of_lt (by have := b.isLt; omega)]
          exact Nat.le_of_lt hab
        apply hcomp ⟨idx.val - n, by omega⟩ ha
        intro j
        refine ⟨fun hf => hf.elim, fun _ hbj => ?_⟩
        have hji : j.val < idx.val - n := j.isLt
        have hneg' := hneg ⟨idx.val - n, by omega⟩ ⟨j.val, by omega⟩ hji
        have hjlt : n + j.val < idx.val := by omega
        have hneg'' : G.neg idx ⟨n + j.val, hjlt⟩ := by
          have : ∀ (u : Fin (n + k)) (hu : u = idx) (h1 : n + j.val < u.val),
              G.neg u ⟨n + j.val, h1⟩ → G.neg idx ⟨n + j.val, hjlt⟩ := by
            rintro _ rfl _ h; exact h
          exact this ⟨n + (idx.val - n), by omega⟩ (Fin.ext (by dsimp; omega)) (by dsimp; omega) hneg'
        have hbj' : history (v b) idx ⟨n + j.val, hjlt⟩ = true := by
          simpa [history, v, show ¬ n + j.val < n by omega] using hbj
        have haj' := (hle ⟨n + j.val, hjlt⟩).2 hneg'' hbj'
        simpa [history, v, show ¬ n + j.val < n by omega] using haj'

theorem gapSystem_false_case {n k : Nat} {E : Transcript n → Prop} {x₀ : Transcript n} (hx : ¬ E x₀) :
    (∀ (i j : Fin k) (h : j.val < i.val),
      (minSignGraph (gapSystem k E)).neg ⟨n + i.val, by omega⟩ ⟨n + j.val, by dsimp; omega⟩) ∧
    2 ^ k - 1 ≤ canonicalWeight (minSignGraph (gapSystem k E)) ∧
    (1 ≤ k → 2 ^ k - 1 ≤ globalRank (minSignGraph (gapSystem k E)) RawSystem.lastBit) := by
  have hall : ∀ (i j : Fin k) (h : j.val < i.val),
      (minSignGraph (gapSystem k E)).neg ⟨n + i.val, by omega⟩ ⟨n + j.val, by dsimp; omega⟩ := by
    intro i j h
    let ti : Fin (n + k) := ⟨n + i.val, by omega⟩
    let tj : Fin ti.val := ⟨n + j.val, by dsimp [ti]; omega⟩
    let p : History ti := fun s => if hs : s.val < n then x₀ ⟨s.val, hs⟩ else false
    change HasNegSign (gapSystem k E) ti tj
    refine ⟨p, ?_, ?_⟩
    · dsimp only [ti]
      simp only [gapSystem, show ¬ n + i.val < n by omega, ↓reduceDIte]
      right; intro r hr
      have : ¬ n + r.val < n := by omega
      by_cases he : (⟨n + r.val, hr⟩ : Fin ti.val) = tj
      · rw [he, updateHistory_self]
      · simp [updateHistory_ne p he, p, this]
    · dsimp only [ti]
      simp only [gapSystem, show ¬ n + i.val < n by omega, ↓reduceDIte]
      rintro (hEx | hnor)
      · apply hx
        convert hEx using 1; funext a
        have hne : (⟨a.val, by have := a.isLt; dsimp [ti]; omega⟩ : Fin ti.val) ≠ tj := by
          intro e; have := congrArg Fin.val e; dsimp [tj] at this; omega
        rw [updateHistory_ne p hne]; simp [p]
      · have := hnor j (by omega)
        simp [tj, updateHistory_self] at this
  exact ⟨hall, allDataNeg_bounds hall⟩

theorem gapRaw_system {nx ny : Nat} (k : Nat) (φ : UnboundedFormula (Fin (nx + ny))) :
    (gapRaw k φ).system = gapSystem k (fun x => ∃ y, φ.eval (Fin.append x y) = true) := by
  funext i h; apply propext
  simp only [RawSystem.system, gapRaw, gapSystem]
  by_cases hi : i.val < nx
  · simp [hi, BooleanCircuit.eval_constant]
  · simp only [hi, ↓reduceDIte, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_either,
      UnboundedFormula.rename_inputs_eval, UnboundedFormula.eval_all, UnboundedFormula.eval_neg,
      UnboundedFormula.eval_input, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨y, hy | hnor⟩
      · left; refine ⟨y, ?_⟩
        convert hy using 2; funext a
        by_cases ha : a.val < nx
        · simp [ha, Fin.append, Fin.addCases, show a.val < i.val by omega]
        · simp [ha, Fin.append, Fin.addCases]; rfl
      · right; intro j hj
        have hne : j.val < i.val - nx := by omega
        have := hnor ⟨j.val, hne⟩
        simpa [Fin.append, Fin.addCases, hj] using this
    · rintro (⟨y, hy⟩ | hnor)
      · refine ⟨y, Or.inl ?_⟩
        convert hy using 2; funext a
        by_cases ha : a.val < nx
        · simp [ha, Fin.append, Fin.addCases, show a.val < i.val by omega]
        · simp [ha, Fin.append, Fin.addCases]; rfl
      · refine ⟨fun _ => false, Or.inr fun j => ?_⟩
        simpa [Fin.append, Fin.addCases, show nx + j.val < i.val by omega] using
          hnor ⟨j.val, by have := i.isLt; have := j.isLt; dsimp [gapRaw] at *; omega⟩ (by have := j.isLt; dsimp; omega)

/-! ### 2. Uniform `BitEmit` emission of `gapRaw` and `Π₂ᴾ` gap reduction -/

theorem gapRaw_writes {A : Type} {s : A → List Bool} {nx ny k : A → Nat}
    (hnx : Counts s nx) (hny : Counts s ny) (hk : Counts s k)
    (φ : ∀ a, UnboundedFormula (Fin (nx a + ny a)))
    (hφ : Writes s (fun a => encodeFormula (φ a))) :
    Writes s (fun a => (gapRaw (k a) (φ a)).encode) := by
  let q := fun a => nx a + k a
  have hq : Counts s q := hnx.add hk
  refine rawSystem_encode_writes hq hny (fun a i => (gapRaw (k a) (φ a)).verify i) ?_
  have col := Counts.column s q
  have rnx := hnx.row q
  have rny := hny.row q
  have isCtx := col.lt rnx
  let mapFn (z : Rows q) (a : Nat) : Nat :=
    if a < nx z.1 then a else z.2.val + (a - nx z.1)
  have hmap : MapIndex (rowInput s q) mapFn := by
    intro X t f hf idx hidx
    have hnx' := rnx.pull f hf
    have hc' := col.pull f hf
    have hlt := hidx.lt hnx'
    exact ((hlt.weight hidx).add (hlt.not.weight (hc'.add (hidx.sub hnx')))).same fun x => by
      dsimp only [mapFn]; split_ifs <;> simp at * <;> omega
  have heForm := Rewire.writer hmap (hφ.row q)
  let rCnt := fun z : Rows q => z.2.val - nx z.1
  have hrCnt : Counts (rowInput s q) rCnt := col.sub rnx
  have hnorBody : Writes (rowInput (rowInput s q) rCnt) (fun u =>
      [false, true, true] ++ ([false, true, false] ++ unary (nx u.1.1 + u.2.val))) :=
    (Writes.fixed _ [false, true, true]).append
      ((Writes.fixed _ [false, true, false]).append ((rnx.row rCnt).add (Counts.column _ rCnt)).unary)
  have hnor := ((Writes.fixed _ [true, false, false]).append hrCnt.unary).append
    (Writes.rows hrCnt (fun z (u : Fin (rCnt z)) =>
      [false, true, true] ++ ([false, true, false] ++ unary (nx z.1 + u.val))) hnorBody)
  have hhdr := (Writes.fixed _ (unary 1)).append (col.add rny).unary
  have hdata := hhdr.append ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (heForm.append hnor))
  have hctx := hhdr.append (Writes.fixed _ [false, false, true])
  refine (Writes.branch isCtx hctx hdata).eq fun z => ?_
  by_cases hi : z.2.val < nx z.1
  · have hv : (gapRaw (k z.1) (φ z.1)).verify z.2 = BooleanCircuit.constant (z.2.val + ny z.1) true := by
      dsimp only [gapRaw]; exact dite_eq_left hi
    simp only [hi, decide_true, ↓reduceIte]
    rw [hv]
    simp [encodeCircuit, encodeFields, BooleanCircuit.constant, BooleanCircuit.ofFormula, encodeFormula,
      List.append_assoc, List.finRange_succ, List.finRange_zero]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, gapRaw, ↓reduceDIte]
    have hrewEq : Rewire.run (mapFn z) .tag (encodeFormula (φ z.1)) =
        encodeFormula ((φ z.1).renameInputs fun a =>
          if ha : a.val < nx z.1 then (⟨a.val, by omega⟩ : Fin (z.2.val + ny z.1))
          else ⟨z.2.val + (a.val - nx z.1), by omega⟩) := by
      rw [← code_fin, ← List.append_nil (code Fin.val _), Rewire.run_code]
      simp only [Rewire.run, List.append_nil, ← code_fin, code_rename]
      congr 1; funext a; dsimp only [Function.comp_def, mapFn]; split_ifs <;> rfl
    rw [hrewEq]
    simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula,
      UnboundedFormula.either, encodeFormula, List.append_assoc,
      List.finRange_succ, List.finRange_zero, rCnt, List.flatMap]

theorem gap_uniform_reduction {L : List Bool → Prop} (hL : InPiTwo L) :
    ∃ (G : Generator) (px py : Polynomial Nat)
      (φ : ∀ w, UnboundedFormula (Fin (px.eval w.length + py.eval w.length))),
      ∀ w : List Bool,
        let F := gapRaw (w.length + 2) (φ w)
        G.generate w = F.encode ∧
        (L w → minSignGraph F.system = (emptySigns F.q).graph ∧
          canonicalWeight (minSignGraph F.system) = F.q ∧
          globalRank (minSignGraph F.system) RawSystem.lastBit = 1) ∧
        (¬ L w → (∀ (i j : Fin (w.length + 2)) (h : j.val < i.val),
            (minSignGraph F.system).neg ⟨px.eval w.length + i.val, by simp [F, gapRaw]⟩
              ⟨px.eval w.length + j.val, by dsimp; omega⟩) ∧
          2 ^ (w.length + 2) - 1 ≤ canonicalWeight (minSignGraph F.system) ∧
          2 ^ (w.length + 2) - 1 ≤ globalRank (minSignGraph F.system) RawSystem.lastBit) := by
  obtain ⟨px, py, φ, hC, hiff⟩ := piTwo_qbf hL
  let idW := Writes.input (id : List Bool → List Bool)
  have hpx := idW.length.eval px
  have hpy := idW.length.eval py
  have hk := idW.length.add (Counts.constant id 2)
  obtain ⟨G, hG⟩ := gapRaw_writes hpx hpy hk φ (Writes.from_function hC id)
  refine ⟨G, px, py, φ, fun w => ?_⟩
  refine ⟨hG w, fun hLw => ?_, fun hnLw => ?_⟩
  · rw [gapRaw_system]
    obtain ⟨h1, h2, h3⟩ := gapSystem_true_case (k := w.length + 2) ((hiff w).mp hLw)
    exact ⟨h1, h2, h3 (by omega)⟩
  · rw [gapRaw_system]
    have hnot := mt (hiff w).mpr hnLw
    push Not at hnot
    obtain ⟨x₀, hx₀⟩ := hnot
    obtain ⟨h1, h2, h3⟩ := gapSystem_false_case (k := w.length + 2)
      (E := fun x => ∃ y, (φ w).eval (Fin.append x y) = true) (x₀ := x₀)
      (fun ⟨y, hy⟩ => hx₀ y hy)
    exact ⟨h1, h2, h3 (by omega)⟩

/-! ### 3. Polynomial-vs-exponential threshold and sound-approximation post-processor -/

/-! Helper proved directly: exponential dominates every `Nat` polynomial. -/
theorem poly_lt_two_pow (Q : Polynomial Nat) :
    ∃ cut : Nat, ∀ m ≥ cut, Q.eval m < 2 ^ (m + 2) - 1 := by
  have hmul : ∀ (c d : Nat), ∃ C : Nat, ∀ m ≥ C, c * (m + 1) ^ d < 2 ^ m := by
    intro c d
    induction d generalizing c with
    | zero =>
      refine ⟨c + 1, fun m hm => ?_⟩
      simp only [pow_zero, Nat.mul_one]
      exact (show c < m by omega).trans (Nat.lt_two_pow_self (n := m))
    | succ d ih =>
      obtain ⟨C1, hC1⟩ := ih (c * 2 ^ d)
      refine ⟨max (2 * C1 + 2) 6, fun m hm => ?_⟩
      let a := m / 2
      have hmle : m + 1 ≤ 2 * (a + 1) := by omega
      have h1 : (c * 2 ^ d) * (a + 1) ^ d < 2 ^ a := hC1 a (by omega)
      have h2 : m + 1 ≤ 2 ^ (m - a) := by
        have hlin : ∀ k ≥ 3, 2 * k + 1 ≤ 2 ^ k := by
          intro k hk; induction k with
          | zero => omega
          | succ k ihk =>
            by_cases hk2 : k ≤ 2
            · interval_cases k <;> omega
            · have := ihk (by omega); rw [Nat.pow_succ]; omega
        have := hlin (m - a) (by omega)
        omega
      calc c * (m + 1) ^ (d + 1) = c * (m + 1) ^ d * (m + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ c * (2 * (a + 1)) ^ d * (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hmle d))
        _ = (c * 2 ^ d * (a + 1) ^ d) * (m + 1) := by rw [Nat.mul_pow]; ring
        _ < 2 ^ a * 2 ^ (m - a) :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos m))
              (Nat.mul_le_mul_left _ h2)
        _ = 2 ^ m := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hpoly_le : ∀ (P : Polynomial Nat) (m : Nat),
      P.eval m ≤ (P.eval 1) * (m + 1) ^ P.natDegree := by
    intro P m
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add, Nat.add_mul]
      exact Nat.add_le_add
        ((hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m)
          (by
            by_cases hp0 : p = 0
            · simp [hp0]
            · exact Polynomial.le_natDegree_of_ne_zero (by
                simp only [Polynomial.coeff_add]
                have := Polynomial.leadingCoeff_ne_zero.mpr hp0
                change p.coeff p.natDegree ≠ 0 at this; omega)))))
        ((hq).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m)
          (by
            by_cases hq0 : q = 0
            · simp [hq0]
            · exact Polynomial.le_natDegree_of_ne_zero (by
                simp only [Polynomial.coeff_add]
                have := Polynomial.leadingCoeff_ne_zero.mpr hq0
                change q.coeff q.natDegree ≠ 0 at this; omega)))))
    | monomial d c =>
      by_cases hc : c = 0
      · simp [hc]
      · simp only [eval_monomial, one_pow, Nat.mul_one, Polynomial.natDegree_monomial, hc, ↓reduceIte]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ m) d)
  obtain ⟨C, hC⟩ := hmul (Q.eval 1) Q.natDegree
  refine ⟨C, fun m hm => ?_⟩
  have h1 := (hpoly_le Q m).trans_lt (hC m hm)
  have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_add]; ring
  have := Nat.one_le_two_pow (n := m)
  omega

/-- Given `px`, checks whether `gBits` encodes a `Signs q` graph (with `q = px(m) + m + 2`)
containing ALL negative edges on the `m + 2` data vertices `px(m) .. q - 1`, and returns
`[true]` iff at least one such negative edge is missing (i.e., `L w` holds!). -/
private def checkGapGraph (px : Polynomial Nat) (gBits : List Bool) : List Bool :=
  let len := gBits.length
  let q := ∑ t : Fin (len + 1), if 2 * (t.val * t.val) ≤ len then 1 else 0
  let q' := q - 1
  let m := ∑ r : Fin (q' + 1), if px.eval r.val + r.val + 2 ≤ q' then 1 else 0
  let m' := m - 1
  let nx := px.eval m'
  let k := m' + 2
  let allNeg := (List.finRange k).all fun i =>
    (List.finRange k).all fun j =>
      if j.val < i.val then
        (gBits.drop (q' * q'))[q' * (nx + i.val) + (nx + j.val)]?.getD false
      else true
  [!allNeg]

private theorem checkGapGraph_computes (px : Polynomial Nat) :
    Computes (checkGapGraph px) := by
  let idW := Writes.input (id : List Bool → List Bool)
  let len := fun g : List Bool => g.length
  have hlen : Counts id len := idW.length
  have hlen1 := hlen.add (Counts.constant id 1)
  have hq : Counts id (fun g => ∑ t : Fin (len g + 1), if 2 * (t.val * t.val) ≤ len g then 1 else 0) := by
    have ct := Counts.column id (fun g => len g + 1)
    exact (hlen1.filter (fun g t => decide (2 * (t.val * t.val) ≤ len g))
      (((Counts.constant _ 2).mul (ct.mul ct)).le (hlen.row _))).same fun g => by simp
  have hq' := hq.sub (Counts.constant id 1)
  let q' (g : List Bool) := (∑ t : Fin (len g + 1), if 2 * (t.val * t.val) ≤ len g then 1 else 0) - 1
  have hq'1 := hq'.add (Counts.constant id 1)
  have hm : Counts id (fun g => ∑ r : Fin (q' g + 1), if px.eval r.val + r.val + 2 ≤ q' g then 1 else 0) := by
    have cr := Counts.column id (fun g => q' g + 1)
    exact (hq'1.filter (fun g r => decide (px.eval r.val + r.val + 2 ≤ q' g))
      ((((cr.eval px).add cr).add (Counts.constant _ 2)).le (hq'.row _))).same fun g => by
        exact Finset.sum_congr rfl fun r _ => by simp
  let m' (g : List Bool) := (∑ r : Fin (q' g + 1), if px.eval r.val + r.val + 2 ≤ q' g then 1 else 0) - 1
  have hm' : Counts id m' := hm.sub (Counts.constant id 1)
  let nx (g : List Bool) := px.eval (m' g)
  let k (g : List Bool) := m' g + 2
  have hnx : Counts id nx := hm'.eval px
  have hk : Counts id k := hm'.add (Counts.constant id 2)
  have hkk : Counts id (fun g => k g * k g) := hk.mul hk
  let kk (g : List Bool) := k g * k g
  have col := Counts.column id kk
  have rk := hk.row kk
  have rnx := hnx.row kk
  have rq' := hq'.row kk
  have rg := idW.row kk
  have ci := col.div rk
  have cj := col.mod rk
  have hlt := cj.lt ci
  have hbit := (rg.drop (rq'.mul rq')).bit ((rq'.mul (rnx.add ci)).add (rnx.add cj))
  have hall := Tests.every hkk (fun g (s : Fin (kk g)) =>
      !(decide (s.val % k g < s.val / k g)) ||
        (g.drop (q' g * q' g))[q' g * (nx g + s.val / k g) + (nx g + s.val % k g)]?.getD false)
    (hlt.not.or hbit)
  obtain ⟨G, hG⟩ := Writes.branch hall.not (Writes.fixed _ [true]) (Writes.fixed _ [false])
  refine ⟨G, funext fun g => (hG g).trans ?_⟩
  have hifb : ∀ b : Bool, (if (!b) = true then [true] else [false]) = [!b] := fun b => by cases b <;> rfl
  change (if (!_) = true then [true] else [false]) = _
  rw [hifb]
  dsimp only [checkGapGraph, len, q', m', nx, k, kk]
  congr 1; congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceIte]
      let s : Fin ((m' g + 2) * (m' g + 2)) := finProdFinEquiv (i, j)
      have hs := h s
      have h1 : s.val / (m' g + 2) = i.val := by
        change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1.val = i.val
        rw [Equiv.symm_apply_apply]
      have h2 : s.val % (m' g + 2) = j.val := by
        change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2.val = j.val
        rw [Equiv.symm_apply_apply]
      rw [h1, h2] at hs
      exact hs.resolve_left (not_not.mpr hji)
    · simp [hji]
  · intro h s
    let ij := finProdFinEquiv.symm s
    have h1 : s.val / (m' g + 2) = ij.1.val := rfl
    have h2 : s.val % (m' g + 2) = ij.2.val := rfl
    rw [h1, h2]
    by_cases hji : ij.2.val < ij.1.val
    · right; have := h ij.1 ij.2; simpa [hji] using this
    · left; exact hji

private theorem sum_filter_le_succ {N a : Nat} (ha : a ≤ N) (P : Nat → Prop) [DecidablePred P]
    (hP : ∀ t, P t ↔ t ≤ a) : (∑ t : Fin (N + 1), if P t.val then 1 else 0) = a + 1 := by
  have heq : (fun t : Fin (N + 1) => if P t.val then 1 else 0) =
      (fun t : Fin (N + 1) => if t.val < a + 1 then 1 else 0) :=
    funext fun t => by simp [hP t.val]
  rw [heq]
  have haux : ∀ M b, b ≤ M → (∑ t : Fin M, if t.val < b then 1 else 0) = b := by
    intro M; induction M with
    | zero => intro b hb; simp; omega
    | succ M ih =>
      intro b hb
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases h : b ≤ M
      · rw [ih b h, ite_eq_right (by omega), Nat.add_zero]
      · have : b = M + 1 := by omega
        subst this
        have h1 : (∑ t : Fin M, if t.val < M + 1 then 1 else 0) = ∑ t : Fin M, if t.val < M then 1 else 0 :=
          Finset.sum_congr rfl fun t _ => by simp [t.isLt, show t.val < M + 1 by omega]
        rw [h1, ih M le_rfl, ite_eq_left (Nat.lt_succ_self M)]
  exact haux (N + 1) (a + 1) (Nat.succ_le_succ ha)

private theorem checkGapGraph_spec (px : Polynomial Nat) (m : Nat) (gBits : List Bool)
    (hlen : gBits.length = 2 * ((px.eval m + (m + 2)) * (px.eval m + (m + 2)))) :
    let q := px.eval m + (m + 2)
    let G := ThresholdEncoding.readSigns q gBits
    checkGapGraph px gBits = [true] ↔
      ¬ ∀ (i j : Fin (m + 2)) (hji : j.val < i.val),
        G.negative ⟨px.eval m + i.val, by omega⟩ ⟨px.eval m + j.val, by dsimp; omega⟩ = true := by
  let q := px.eval m + (m + 2)
  have hqdef : gBits.length = 2 * (q * q) := hlen
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hqLe : q ≤ gBits.length := by nlinarith
  have hqEq : (∑ t : Fin (gBits.length + 1), if 2 * (t.val * t.val) ≤ gBits.length then 1 else 0) = q + 1 := by
    refine sum_filter_le_succ hqLe (fun t => 2 * (t * t) ≤ gBits.length) fun t => ?_
    rw [hqdef]; constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hmLe : m ≤ q := by simp [q]; omega
  have hmEq : (∑ r : Fin (q + 1), if px.eval r.val + r.val + 2 ≤ q then 1 else 0) = m + 1 := by
    refine sum_filter_le_succ hmLe (fun r => px.eval r + r + 2 ≤ q) fun r => ?_
    constructor
    · intro h; by_contra hgt
      have h1 : m ≤ r := by omega
      have h2 : px.eval m ≤ px.eval r := nat_polynomial_eval_monotone px h1
      dsimp [q] at h; omega
    · intro h; have h2 : px.eval r ≤ px.eval m := nat_polynomial_eval_monotone px h; dsimp [q]; omega
  have hq' : (∑ t : Fin (gBits.length + 1), if 2 * (t.val * t.val) ≤ gBits.length then 1 else 0) - 1 = q := by omega
  have hm' : (∑ r : Fin (q + 1), if px.eval r.val + r.val + 2 ≤ q then 1 else 0) - 1 = m := by omega
  unfold checkGapGraph
  dsimp only
  have haux : ∀ (qv mv : Nat), qv = q → mv = m →
      (([!((List.finRange (mv + 2)).all fun i => (List.finRange (mv + 2)).all fun j =>
          if j.val < i.val then
            (gBits.drop (qv * qv))[qv * (px.eval mv + i.val) + (px.eval mv + j.val)]?.getD false
          else true)] = [true]) ↔
      ¬ ∀ (i j : Fin (m + 2)) (hji : j.val < i.val),
        (ThresholdEncoding.readSigns q gBits).negative ⟨px.eval m + i.val, by omega⟩ ⟨px.eval m + j.val, by dsimp; omega⟩ = true) := by
    rintro _ _ rfl rfl
    simp only [List.cons.injEq, and_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, List.all_eq_true, List.mem_finRange, true_implies]
    refine not_congr (forall_congr' fun i => forall_congr' fun j => ?_)
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceIte, ThresholdEncoding.readSigns,
        ThresholdEncoding.readSign, ThresholdEncoding.readTable, List.getD_eq_getElem?_getD,
        finProdFinEquiv]
      simp [Nat.mul_comm, Nat.add_comm]
    · simp [hji]
  exact haux _ _ hq' (by rw [hq']; exact hm')

private theorem checkGapGraph_decides {px py : Polynomial Nat}
    {φ : ∀ w, UnboundedFormula (Fin (px.eval w.length + py.eval w.length))}
    {L : List Bool → Prop} {approx : Polynomial Nat} {useRank : Bool}
    (w : List Bool) (gBits : List Bool)
    (hTrue : L w →
      minSignGraph (gapRaw (w.length + 2) (φ w)).system = (emptySigns (gapRaw (w.length + 2) (φ w)).q).graph ∧
      canonicalWeight (minSignGraph (gapRaw (w.length + 2) (φ w)).system) = (gapRaw (w.length + 2) (φ w)).q ∧
      globalRank (minSignGraph (gapRaw (w.length + 2) (φ w)).system) RawSystem.lastBit = 1)
    (hFalse : ¬ L w →
      ∀ (i j : Fin (w.length + 2)) (hji : j.val < i.val),
        (minSignGraph (gapRaw (w.length + 2) (φ w)).system).neg
          ⟨px.eval w.length + i.val, by simp [gapRaw]⟩ ⟨px.eval w.length + j.val, by dsimp; omega⟩)
    (hgap : approx.eval (gapRaw (w.length + 2) (φ w)).encode.length * (px.eval w.length + (w.length + 2)) <
      2 ^ (w.length + 2) - 1)
    (hsound : SoundApproxOutput (gapRaw (w.length + 2) (φ w)) approx useRank gBits) :
    checkGapGraph px gBits = [characteristic L w] := by
  obtain ⟨hlen, hresp, happrox⟩ := hsound
  have hspec := checkGapGraph_spec px w.length gBits (by simpa [gapRaw] using hlen)
  have hlen1 : (checkGapGraph px gBits).length = 1 := rfl
  rcases hout : checkGapGraph px gBits with _ | ⟨b, _ | _⟩
  · simp [hout] at hlen1
  · simp only [List.cons.injEq, and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [characteristic, decide_eq_true_eq]
    dsimp only at hspec
    rw [show (b = true) ↔ [b] = [true] by simp, ← hout, hspec]
    constructor
    · intro hmiss
      by_contra hnLw
      apply hmiss; intro i j hji
      exact (minSignGraph_le hresp).2 _ _ (hFalse hnLw i j hji)
    · intro hLw hall
      obtain ⟨_, hW, hA⟩ := hTrue hLw
      obtain ⟨hWg, hAg⟩ := allDataNeg_bounds (G := (ThresholdEncoding.readSigns (gapRaw (w.length + 2) (φ w)).q gBits).graph) hall
      cases useRank with
      | true =>
        simp only [↓reduceIte, hA, Nat.mul_one] at happrox
        have hAg' : 2 ^ (w.length + 2) - 1 ≤ globalRank (ThresholdEncoding.readSigns (gapRaw (w.length + 2) (φ w)).q gBits).graph RawSystem.lastBit :=
          hAg (by omega)
        have hpos : 1 ≤ px.eval w.length + (w.length + 2) := by omega
        have hmul : approx.eval (gapRaw (w.length + 2) (φ w)).encode.length ≤
            approx.eval (gapRaw (w.length + 2) (φ w)).encode.length * (px.eval w.length + (w.length + 2)) :=
          Nat.le_mul_of_pos_right _ hpos
        exact Nat.not_lt.mpr (hAg'.trans (happrox.trans hmul)) hgap
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hW] at happrox
        have hWg' : 2 ^ (w.length + 2) - 1 ≤ canonicalWeight (ThresholdEncoding.readSigns (gapRaw (w.length + 2) (φ w)).q gBits).graph := hWg
        exact Nat.not_lt.mpr (hWg'.trans happrox) hgap
  · simp [hout] at hlen1

private theorem gap_cutoff (approx : Polynomial Nat) (red : Generator) (px : Polynomial Nat) :
    ∃ cut : Nat, ∀ m ≥ cut, ∀ s : Nat, s ≤ red.queryClock.eval m →
      approx.eval s * (px.eval m + (m + 2)) < 2 ^ (m + 2) - 1 := by
  obtain ⟨cut, hcut⟩ := poly_lt_two_pow (approx.comp red.queryClock * (px + X + C 2))
  refine ⟨cut, fun m hm s hs => ?_⟩
  have h1 := nat_polynomial_eval_monotone approx hs
  have h2 := hcut m hm
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C] at h2
  calc approx.eval s * (px.eval m + (m + 2))
      ≤ approx.eval (red.queryClock.eval m) * (px.eval m + m + 2) := by
        rw [Nat.add_assoc]; exact Nat.mul_le_mul_right _ h1
    _ < 2 ^ (m + 2) - 1 := h2

/-! ### 4. Coin-prefix scaling lemma for `BPP` / `BPP^NP` -/

private theorem eventCount_take {a b : Nat} (h : a ≤ b) (P : Transcript a → Prop) :
    eventCount (Transcript b) (fun t => P (fun i => t (i.castLE h))) * Fintype.card (Transcript a) =
      eventCount (Transcript a) P * Fintype.card (Transcript b) := by
  classical
  let e : Transcript b ≃ Transcript a × Transcript (b - a) :=
    { toFun := fun t => (fun i => t (i.castLE h), fun j => t ⟨a + j.val, by omega⟩)
      invFun := fun p i => if hi : i.val < a then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - a, by omega⟩
      left_inv := fun t => by funext i; by_cases hi : i.val < a <;> simp [hi]; congr 1; ext; simp; omega
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun j => by simp) }
  have h1 : eventCount (Transcript b) (fun t => P (fun i => t (i.castLE h))) =
      eventCount (Transcript a × Transcript (b - a)) (fun p => P p.1) := by
    unfold eventCount
    refine Finset.card_bij (fun t _ => e t) (fun t ht => by simpa [e] using ht)
      (fun _ _ _ _ h => e.injective h) (fun p hp => ⟨e.symm p, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [e] using hp, e.apply_symm_apply p⟩)
  have h2 : eventCount (Transcript a × Transcript (b - a)) (fun p => P p.1) =
      eventCount (Transcript a) P * Fintype.card (Transcript (b - a)) := by
    unfold eventCount
    rw [show (Finset.univ.filter fun p : Transcript a × Transcript (b - a) => P p.1) =
        (Finset.univ.filter P) ×ˢ Finset.univ by ext ⟨x, y⟩; simp,
      Finset.card_product, Finset.card_univ]
  rw [h1, h2, Fintype.card_congr e, Fintype.card_prod]
  ring

private theorem err_bound_take {a b : Nat} (h : a ≤ b) (P : Transcript a → Prop)
    (herr : 3 * eventCount (Transcript a) P ≤ Fintype.card (Transcript a)) :
    3 * eventCount (Transcript b) (fun t => P (fun i => t (i.castLE h))) ≤ Fintype.card (Transcript b) := by
  have hpos : 0 < Fintype.card (Transcript a) := Fintype.card_pos
  have heq := eventCount_take h P
  have h1 : 3 * eventCount (Transcript b) (fun t => P (fun i => t (i.castLE h))) * Fintype.card (Transcript a) ≤
      Fintype.card (Transcript b) * Fintype.card (Transcript a) := by
    rw [Nat.mul_assoc, heq, ← Nat.mul_assoc, Nat.mul_comm (Fintype.card (Transcript b))]
    exact Nat.mul_le_mul_right _ herr
  exact Nat.le_of_mul_le_mul_right h1 hpos

/-! ### 5. Four inapproximability barrier theorems (`P`, `P^NP`, `BPP`, `BPP^NP`) -/

/-- E3 (P barrier): a deterministic polynomial-time algorithm outputting a sound
polynomial-factor approximation to `globalRank` (`useRank = true`) or `canonicalWeight`
(`useRank = false`) implies `Π₂ᴾ ⊆ P`. -/
theorem approx_barrier_P (approx : Polynomial Nat) (useRank : Bool) (alg : Generator)
    (halg : ∀ F : RawSystem, SoundApproxOutput F approx useRank (alg.generate F.encode)) :
    ∀ L : List Bool → Prop, InPiTwo L → InP L := by
  intro L hL
  obtain ⟨red, px, py, φ, hred⟩ := gap_uniform_reduction hL
  obtain ⟨chk, hchk⟩ := checkGapGraph_computes px
  obtain ⟨cut, hcut⟩ := gap_cutoff approx red px
  obtain ⟨comb, hcomb⟩ := BitEmit.compose (BitEmit.compose ⟨red, rfl⟩ ⟨alg, rfl⟩) ⟨chk, rfl⟩
  refine inP_of_eventually cut comb fun w hw => ?_
  obtain ⟨hgen, hT, hF⟩ := hred w
  have hgap := hcut w.length hw _ (hgen ▸ IndexedGenerator.output_length red w)
  have hcw : comb.generate w = checkGapGraph px (alg.generate (gapRaw (w.length + 2) (φ w)).encode) := by
    simpa [hgen, hchk] using congrFun hcomb w
  rw [hcw]
  exact checkGapGraph_decides w _ hT (fun hn => (hF hn).1) hgap (halg _)

/-- E3 (`P^NP` barrier): a `P^NP` sound polynomial-factor approximation implies `Π₂ᴾ ⊆ P^NP`. -/
theorem approx_barrier_PNP (approx : Polynomial Nat) (useRank : Bool)
    (O : List Bool → Prop) (hO : InNP O) (alg : Machine) (time : Polynomial Nat)
    (halg : ∀ F : RawSystem, ∃ gBits,
      Returns alg (characteristic O) F.encode gBits (time.eval F.encode.length) ∧
      SoundApproxOutput F approx useRank gBits) :
    ∀ L : List Bool → Prop, InPiTwo L → InPNP L := by
  intro L hL
  obtain ⟨red, px, py, φ, hred⟩ := gap_uniform_reduction hL
  obtain ⟨chk, hchk⟩ := checkGapGraph_computes px
  obtain ⟨cut, hcut⟩ := gap_cutoff approx red px
  let midM := BitQuerySubstitution.front red alg
  let fullM := PostCompose.machine midM chk
  let sPoly := red.queryClock
  let t1 : Polynomial Nat := red.clock + time.comp sPoly + C 2 * sPoly + C 4
  let qPoly : Polynomial Nat := px + X + C 2
  let gLen : Polynomial Nat := C 2 * (qPoly * qPoly)
  let tFull : Polynomial Nat := t1 + chk.clock.comp gLen + C 2 * gLen + C 2
  refine inPNP_of_eventually cut O hO fullM tFull fun w hw => ?_
  obtain ⟨hgen, hT, hF⟩ := hred w
  let F := gapRaw (w.length + 2) (φ w)
  obtain ⟨gBits, hret, hsound⟩ := halg F
  have hgap := hcut w.length hw _ (hgen ▸ IndexedGenerator.output_length red w)
  have hdec := checkGapGraph_decides w gBits hT (fun hn => (hF hn).1) hgap hsound
  have hsle : F.encode.length ≤ sPoly.eval w.length := hgen ▸ IndexedGenerator.output_length red w
  have hm1 := Returns.front hret red hgen
  have hm2 := PostCompose.returns midM chk hm1
  have hgl : gBits.length = gLen.eval w.length := by
    have := hsound.1; simp [gLen, qPoly, F, gapRaw] at this ⊢; omega
  have hchkEq : chk.generate gBits = [characteristic L w] := by simpa [hchk] using hdec
  rw [hchkEq] at hm2
  refine Returns.weaken hm2 ?_
  have ht : time.eval F.encode.length ≤ time.eval (sPoly.eval w.length) := nat_polynomial_eval_monotone time hsle
  simp only [tFull, t1, hgl, eval_add, eval_mul, eval_comp, eval_C]
  linarith

/-- E3 (`BPP` barrier): a `BPP` sound polynomial-factor approximation implies `Π₂ᴾ ⊆ BPP`. -/
theorem approx_barrier_BPP (approx : Polynomial Nat) (useRank : Bool)
    (alg : Generator) (coins : Polynomial Nat)
    (halg : ∀ F : RawSystem,
      3 * eventCount (Transcript (coins.eval F.encode.length))
            (fun t => ¬ SoundApproxOutput F approx useRank (alg.generate (beforeInput F.encode t))) ≤
        Fintype.card (Transcript (coins.eval F.encode.length))) :
    ∀ L : List Bool → Prop, InPiTwo L → InBPP L := by
  intro L hL
  obtain ⟨red, px, py, φ, hred⟩ := gap_uniform_reduction hL
  obtain ⟨chk, hchk⟩ := checkGapGraph_computes px
  obtain ⟨cut, hcut⟩ := gap_cutoff approx red px
  let coins' : Polynomial Nat := coins.comp red.queryClock
  let idW := Writes.input (id : List Bool → List Bool)
  have hl := idW.ones
  have hw := (idW.drop (hl.add (Counts.constant id 1))).take hl
  have ht := (idW.drop (hl.add (Counts.constant id 1))).drop hl
  have hf := hw.map ⟨red, rfl⟩
  have hc := hf.length.eval coins
  have hcomb := ((mkFrame hf (ht.take hc)).map ⟨alg, rfl⟩).map ⟨chk, rfl⟩
  obtain ⟨G, hG⟩ := hcomb
  refine inBPP_of_eventually cut G coins' fun w hwCut => ?_
  obtain ⟨hgen, hT, hF⟩ := hred w
  let F := gapRaw (w.length + 2) (φ w)
  have hsle : F.encode.length ≤ red.queryClock.eval w.length := hgen ▸ IndexedGenerator.output_length red w
  have hcle : coins.eval F.encode.length ≤ coins'.eval w.length :=
    by simpa [coins'] using nat_polynomial_eval_monotone coins hsle
  let out (t : Transcript (coins'.eval w.length)) : Bool :=
    (G.generate (beforeInput w t)).headD false
  have hGeq (t : Transcript (coins'.eval w.length)) :
      G.generate (beforeInput w t) =
        checkGapGraph px (alg.generate (beforeInput F.encode (fun i => t (i.castLE hcle)))) := by
    have hfr : let l := (indexOnes.apply false (beforeInput w t)).length
        ((beforeInput w t).drop (l + 1)).take l = w ∧
        ((beforeInput w t).drop (l + 1)).drop l = List.ofFn t := by
      simp [beforeInput, frame, List.append_assoc, first_ones, List.drop_left' (unary_length _)]
    have htk : (List.ofFn t).take (coins.eval F.encode.length) =
        List.ofFn (fun i => t (i.castLE hcle)) := by
      apply List.ext_getElem <;> simp [hcle]
    have hg := hG (beforeInput w t)
    dsimp only [id] at hg
    have hf1 := hfr.1; have hf2 := hfr.2
    rw [hg, show chk.generate _ = checkGapGraph px _ from congrFun hchk _, hf1, hf2, hgen, htk]
    rfl
  refine ⟨out, fun t => ?_, ?_⟩
  · rw [hGeq t]; unfold out; rw [hGeq t]; rfl
  · have hgap := hcut w.length hwCut _ hsle
    have hmono : eventCount (Transcript (coins'.eval w.length)) (fun t => out t ≠ characteristic L w) ≤
        eventCount (Transcript (coins'.eval w.length))
          (fun t => ¬ SoundApproxOutput F approx useRank
            (alg.generate (beforeInput F.encode (fun i => t (i.castLE hcle))))) := by
      apply eventCount_mono; intro t hbad hsnd
      apply hbad
      unfold out; rw [hGeq t, checkGapGraph_decides w _ hT (fun hn => (hF hn).1) hgap hsnd]; rfl
    exact (Nat.mul_le_mul_left 3 hmono).trans (err_bound_take hcle _ (halg F))

/-- E3 (`BPP^NP` barrier): a `BPP^NP` sound polynomial-factor approximation implies `Π₂ᴾ ⊆ BPP^NP`. -/
theorem approx_barrier_BPPNP (approx : Polynomial Nat) (useRank : Bool)
    (O : List Bool → Prop) (hO : InNP O) (alg : Machine) (coins time : Polynomial Nat)
    (halg : ∀ F : RawSystem, ∃ out : Transcript (coins.eval F.encode.length) → List Bool,
      (∀ t, Returns alg (characteristic O) (beforeInput F.encode t) (out t) (time.eval F.encode.length)) ∧
      3 * eventCount (Transcript (coins.eval F.encode.length))
            (fun t => ¬ SoundApproxOutput F approx useRank (out t)) ≤
        Fintype.card (Transcript (coins.eval F.encode.length))) :
    ∀ L : List Bool → Prop, InPiTwo L → InBPPNP L := by
  intro L hL
  obtain ⟨red, px, py, φ, hred⟩ := gap_uniform_reduction hL
  obtain ⟨chk, hchk⟩ := checkGapGraph_computes px
  obtain ⟨cut, hcut⟩ := gap_cutoff approx red px
  let coins' : Polynomial Nat := coins.comp red.queryClock
  let idW := Writes.input (id : List Bool → List Bool)
  have hl := idW.ones
  have hw := (idW.drop (hl.add (Counts.constant id 1))).take hl
  have ht := (idW.drop (hl.add (Counts.constant id 1))).drop hl
  have hf := hw.map ⟨red, rfl⟩
  have hc := hf.length.eval coins
  obtain ⟨prep, hprep⟩ := mkFrame hf (ht.take hc)
  let midM := BitQuerySubstitution.front prep alg
  let fullM := PostCompose.machine midM chk
  let sPoly := red.queryClock
  let inLen : Polynomial Nat := X + 1 + X + coins'
  let midLen : Polynomial Nat := sPoly + 1 + sPoly + coins'
  let t1 : Polynomial Nat := prep.clock.comp inLen + time.comp sPoly + C 2 * midLen + C 4
  let qPoly : Polynomial Nat := px + X + C 2
  let gLen : Polynomial Nat := C 2 * (qPoly * qPoly)
  let outCap : Polynomial Nat := midLen + C (BitOracleReplace.pushBound alg) * time.comp sPoly
  let tFull' : Polynomial Nat := t1 + chk.clock.comp outCap + C 2 * outCap + C 2
  apply inBPPNP_of_eventually
  refine ⟨O, hO, cut, fullM, coins', tFull', fun w hwCut => ?_⟩
  obtain ⟨hgen, hT, hF⟩ := hred w
  let F := gapRaw (w.length + 2) (φ w)
  obtain ⟨out, hret, herr⟩ := halg F
  have hsle : F.encode.length ≤ sPoly.eval w.length := hgen ▸ IndexedGenerator.output_length red w
  have hcle : coins.eval F.encode.length ≤ coins'.eval w.length :=
    by simpa [coins'] using nat_polynomial_eval_monotone coins hsle
  let decOut (t : Transcript (coins'.eval w.length)) : Bool :=
    (checkGapGraph px (out (fun i => t (i.castLE hcle)))).headD false
  refine ⟨decOut, fun t => ?_, ?_⟩
  · let t' : Transcript (coins.eval F.encode.length) := fun i => t (i.castLE hcle)
    have hprepEq : prep.generate (beforeInput w t) = beforeInput F.encode t' := by
      have hfr : let l := (indexOnes.apply false (beforeInput w t)).length
          ((beforeInput w t).drop (l + 1)).take l = w ∧
          ((beforeInput w t).drop (l + 1)).drop l = List.ofFn t := by
        simp [beforeInput, frame, List.append_assoc, first_ones, List.drop_left' (unary_length _)]
      have htk : (List.ofFn t).take (coins.eval F.encode.length) = List.ofFn t' := by
        apply List.ext_getElem <;> simp [t', hcle]
      have hp := hprep (beforeInput w t)
      dsimp only [id] at hp
      have hf1 := hfr.1; have hf2 := hfr.2
      rw [hp, hf1, hf2, hgen, htk]; rfl
    have hr := hret t'
    have hm1 := Returns.front hr prep hprepEq
    have hm2 := PostCompose.returns midM chk hm1
    have hchkEq : chk.generate (out t') = [decOut t] := by
      rw [show chk.generate (out t') = checkGapGraph px (out t') from congrFun hchk _]
      rfl
    rw [hchkEq] at hm2
    have hmidLe : (beforeInput F.encode t').length ≤ midLen.eval w.length := by
      simp only [beforeInput, frame, List.length_append, unary_length, List.length_ofFn,
        midLen, eval_add, eval_one]; omega
    have houtLe : (out t').length ≤ outCap.eval w.length := by
      obtain ⟨c, ⟨run⟩, _, houtC⟩ := hr
      have hsteps : ∀ k (cfg : alg.base.Cfg),
          (flip Option.bind (alg.step (characteristic O)))^[k] (some (initial alg (beforeInput F.encode t'))) = some cfg →
          (cfg.stk alg.base.k₁).length ≤ (beforeInput F.encode t').length + k * BitOracleReplace.pushBound alg := by
        intro k; induction k with
        | zero =>
          intro cfg hcfg; cases Option.some.inj hcfg
          dsimp [initial, Turing.initList, Function.update]
          split_ifs with h
          · have hcl : ∀ (k1 k2 : alg.base.K) (he : k2 = k1) (e : List (alg.base.Γ k1) = List (alg.base.Γ k2))
                (l : List (alg.base.Γ k1)), (cast e l).length = l.length := by
              rintro _ _ rfl _ _; rfl
            rw [hcl alg.base.k₀ alg.base.k₁ h]; simp
          · simp
        | succ k ih =>
          intro cfg hcfg
          rw [Function.iterate_succ_apply'] at hcfg
          cases hprev : (flip Option.bind (alg.step (characteristic O)))^[k] (some (initial alg (beforeInput F.encode t'))) with
          | none => rw [hprev] at hcfg; cases hcfg
          | some prev =>
            rw [hprev] at hcfg
            have h1 := ih prev hprev
            have h2 := BitOracleReplace.source_step_length hcfg alg.base.k₁
            rw [Nat.succ_mul]; omega
      have hlenC := hsteps run.steps c run.evals_in_steps
      have hstLe : run.steps ≤ time.eval F.encode.length := run.steps_le_m
      have htLe := nat_polynomial_eval_monotone time hsle
      rw [← houtC, List.length_map]
      simp only [outCap, eval_add, eval_mul, eval_C, eval_comp]
      calc (c.stk alg.base.k₁).length
          ≤ (beforeInput F.encode t').length + run.steps * BitOracleReplace.pushBound alg := hlenC
        _ ≤ midLen.eval w.length + time.eval (sPoly.eval w.length) * BitOracleReplace.pushBound alg :=
            Nat.add_le_add hmidLe (Nat.mul_le_mul_right _ (hstLe.trans htLe))
        _ = _ := by rw [Nat.mul_comm]
    refine Returns.weaken hm2 ?_
    have hinEq : (beforeInput w t).length = inLen.eval w.length := by
      simp [beforeInput, frame, unary_length, inLen]; omega
    have htLe : time.eval F.encode.length ≤ time.eval (sPoly.eval w.length) := nat_polynomial_eval_monotone time hsle
    have hchkLe : chk.clock.eval (out t').length ≤ chk.clock.eval (outCap.eval w.length) := nat_polynomial_eval_monotone chk.clock houtLe
    simp only [tFull', t1, hinEq, eval_add, eval_mul, eval_comp, eval_C]
    linarith
  · have hgap := hcut w.length hwCut _ hsle
    have hmono : eventCount (Transcript (coins'.eval w.length)) (fun t => decOut t ≠ characteristic L w) ≤
        eventCount (Transcript (coins'.eval w.length))
          (fun t => ¬ SoundApproxOutput F approx useRank (out (fun i => t (i.castLE hcle)))) := by
      apply eventCount_mono; intro t hbad hsnd
      apply hbad
      unfold decOut
      rw [checkGapGraph_decides w _ hT (fun hn => (hF hn).1) hgap hsnd]; rfl
    exact (Nat.mul_le_mul_left 3 hmono).trans (err_bound_take hcle _ herr)

end NPOracle.SemanticGraph
