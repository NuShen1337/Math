import Theoretical.Semantic.SemanticGraphE2Model
import Theoretical.Semantic.SemanticGraphE1
import Paper.Score
import Paper.Alternation
import Theoretical.Hierarchy.Toda.TodaRewire
import Theoretical.Hierarchy.Toda.TodaEmit

/-! E2: Unique minimality of the canonical full-history signed DAG `minSignGraph`
under every inclusion-monotone functional (including `dagSignCount`, `canonicalWeight`,
and `globalRank`), and `FP_∥^{Σ₂ᴾ}`-completeness of exact graph extraction
`minGraphBits` under polynomial-time metric reductions. -/

namespace NPOracle.SemanticGraph

open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit TodaExistential.Timed TodaExistential.Emit CertificateVerifier BitOracleTime

/-! ### 1. Monotonicity of `canonicalWeight`, `globalRank`, and `signCount` -/

theorem positivePath_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H)
    {i j : Fin q} (hp : PositivePath G i j) : PositivePath H i j := by
  induction hp with
  | nil => exact .nil i
  | snoc hjk _ he ih => exact .snoc hjk ih (h.1 _ _ he)

theorem derived_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H)
    {i j : Fin q} (hd : Derived G i j) : Derived H i j := by
  obtain ⟨k, hik, hneg, hpath⟩ := hd
  exact ⟨k, hik, h.2 _ _ hneg, positivePath_mono h hpath⟩

theorem nodeWeight_eq_pathWeight {q : Nat} (G : SignedDAG q) :
    nodeWeight G = pathWeight G :=
  weight_unique (fun i => by rw [nodeWeight.eq_1 G i]; rfl) (pathWeight_equation G)

theorem nodeWeight_equation {q : Nat} (G : SignedDAG q) (i : Fin q) :
    nodeWeight G i = 1 + total (fun j => indicator (Derived G i j) (nodeWeight G j)) := by
  rw [nodeWeight.eq_1 G i]; rfl

theorem nodeWeight_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H) (i : Fin q) :
    nodeWeight G i ≤ nodeWeight H i := by
  suffices aux : ∀ k (i : Fin q), q - i.val = k → nodeWeight G i ≤ nodeWeight H i from aux _ i rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    rw [nodeWeight_equation G i, nodeWeight_equation H i]
    apply Nat.add_le_add_left
    apply total_le
    intro j
    by_cases hd : Derived G i j
    · rw [indicator_true hd, indicator_true (derived_mono h hd)]
      have hlt := derived_lt hd
      exact ih (q - j.val) (by omega) j rfl
    · rw [indicator_false hd]; exact Nat.zero_le _

theorem canonicalWeight_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H) :
    canonicalWeight G ≤ canonicalWeight H :=
  total_le fun i => nodeWeight_mono h i

theorem localLE_anti {q : Nat} {G H : SignedDAG q} (h : SubDAG G H)
    {i : Fin q} {p r : History i} (hle : LocalLE H i p r) : LocalLE G i p r :=
  fun j => ⟨fun hp => (hle j).1 (h.1 i j hp), fun hn => (hle j).2 (h.2 i j hn)⟩

theorem respects_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H)
    {F : System q} (hF : Respects G F) : Respects H F :=
  fun i p r hle => hF i p r (localLE_anti h hle)

theorem rankAtLeast_mono {q k : Nat} {G H : SignedDAG q} (h : SubDAG G H)
    {g : Transcript q → Bool} {S : System q} (hr : RankAtLeast G g S k) :
    RankAtLeast H g S k := by
  obtain ⟨F, v, h0, ha, hc, hF⟩ := hr
  exact ⟨F, v, h0, ha, hc, fun a => ⟨respects_mono h (hF a).1, (hF a).2⟩⟩

private theorem foldl_max_le (xs : List Nat) (init b : Nat) (hi : init ≤ b) (hx : ∀ x ∈ xs, x ≤ b) :
    xs.foldl max init ≤ b := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (max init x) (max_le hi (hx x List.mem_cons_self))
      (fun y hy => hx y (List.mem_cons_of_mem x hy))

private theorem le_foldl_max_init (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left init x).trans (ih (max init x))

private theorem le_foldl_max_mem (xs : List Nat) (init x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact (le_max_right init x).trans (le_foldl_max_init ys (max init x))
    · exact ih (max init y) hy

private theorem foldl_max_mem_or_init (xs : List Nat) (init : Nat) :
    xs.foldl max init = init ∨ xs.foldl max init ∈ xs := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (max init x) with he | hm
    · rw [List.foldl_cons, he]
      rcases le_total init x with h | h
      · exact Or.inr (by simp [max_eq_right h])
      · exact Or.inl (max_eq_left h)
    · exact Or.inr (List.mem_cons_of_mem x hm)

theorem globalRank_spec {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) :
    IsRank G g (topSystem q) (globalRank G g) := by
  classical
  have htop : Respects G (topSystem q) := fun _ _ _ _ _ => trivial
  obtain ⟨r, hr, hrmax⟩ := rank_exists G g (topSystem q) htop
  have hlt : r < 2 ^ q := rank_bound htop hr
  have hmem : r ∈ (List.range (2 ^ q)).filter (fun k => decide (RankAtLeast G g (topSystem q) k)) := by
    simp [hlt, hr]
  have hge : r ≤ globalRank G g := le_foldl_max_mem _ 0 r hmem
  have hle : globalRank G g ≤ r := by
    refine foldl_max_le _ 0 r (Nat.zero_le _) fun k hk => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
    exact hrmax k hk.2
  have heq : globalRank G g = r := le_antisymm hle hge
  exact heq ▸ ⟨hr, hrmax⟩

theorem globalRank_eq_of_isRank {q k : Nat} {G : SignedDAG q} {g : Transcript q → Bool}
    (h : IsRank G g (topSystem q) k) : globalRank G g = k := by
  have hs := globalRank_spec G g
  exact le_antisymm (h.2 _ hs.1) (hs.2 _ h.1)

theorem globalRank_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H) (g : Transcript q → Bool) :
    globalRank G g ≤ globalRank H g :=
  (globalRank_spec H g).2 _ (rankAtLeast_mono h (globalRank_spec G g).1)

theorem signCount_eq_dagSignCount {q : Nat} (G : Signs q) :
    signCount G = dagSignCount G.graph := by
  unfold signCount dagSignCount Signs.graph
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases hp : G.positive i j <;> cases hn : G.negative i j <;> simp [hp, hn]

theorem dagSignCount_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H) :
    dagSignCount G ≤ dagSignCount H := by
  unfold dagSignCount
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Nat.add_le_add ?_ ?_
  · by_cases h1 : G.pos i j <;> simp [h1, h.1 i j]
  · by_cases h1 : G.neg i j <;> simp [h1, h.2 i j]

theorem subDAG_antisymm {q : Nat} {G H : SignedDAG q} (h1 : SubDAG G H) (h2 : SubDAG H G) :
    G = H := by
  cases G; cases H
  congr
  · funext i j; exact propext ⟨h1.1 i j, h2.1 i j⟩
  · funext i j; exact propext ⟨h1.2 i j, h2.2 i j⟩

theorem subDAG_eq_of_dagSignCount_le {q : Nat} {G H : SignedDAG q}
    (h : SubDAG G H) (hc : dagSignCount H ≤ dagSignCount G) : G = H := by
  apply subDAG_antisymm h
  classical
  have hle_row (i : Fin q) :
      ∑ j : Fin i.val, ((if G.pos i j then 1 else 0) + (if G.neg i j then 1 else 0)) ≤
      ∑ j : Fin i.val, ((if H.pos i j then 1 else 0) + (if H.neg i j then 1 else 0)) :=
    Finset.sum_le_sum fun j _ => by
      by_cases h1 : G.pos i j <;> by_cases h2 : G.neg i j <;>
        simp [h1, h2] <;>
        (try simp [h.1 i j h1]) <;> (try simp [h.2 i j h2])
  have heq_row : ∀ i : Fin q,
      ∑ j : Fin i.val, ((if G.pos i j then 1 else 0) + (if G.neg i j then 1 else 0)) =
      ∑ j : Fin i.val, ((if H.pos i j then 1 else 0) + (if H.neg i j then 1 else 0)) := by
    have hsum : (∑ i : Fin q, ∑ j : Fin i.val, ((if G.pos i j then 1 else 0) + (if G.neg i j then 1 else 0))) =
        ∑ i : Fin q, ∑ j : Fin i.val, ((if H.pos i j then 1 else 0) + (if H.neg i j then 1 else 0)) :=
      le_antisymm (by simpa [dagSignCount] using dagSignCount_mono h) (by simpa [dagSignCount] using hc)
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun a _ => hle_row a)).mp hsum i (Finset.mem_univ i)
  have heq_cell (i : Fin q) (j : Fin i.val) :
      ((if G.pos i j then 1 else 0) + (if G.neg i j then 1 else 0)) =
      ((if H.pos i j then 1 else 0) + (if H.neg i j then 1 else 0)) := by
    exact (Finset.sum_eq_sum_iff_of_le fun b _ => by
      by_cases h1 : G.pos i b <;> by_cases h2 : G.neg i b <;>
        simp [h1, h2] <;> (try simp [h.1 i b h1]) <;> (try simp [h.2 i b h2])).mp
      (heq_row i) j (Finset.mem_univ j)
  constructor <;> intro i j hij
  · have := heq_cell i j
    by_contra hng
    by_cases h2 : G.neg i j
    · simp [hng, hij, h2, h.2 i j h2] at this
    · by_cases h2' : H.neg i j <;> simp [hng, hij, h2, h2'] at this
  · have := heq_cell i j
    by_contra hng
    by_cases h1 : G.pos i j
    · simp [hng, hij, h1, h.1 i j h1] at this
    · by_cases h1' : H.pos i j <;> simp [hng, hij, h1, h1'] at this

theorem signCount_mono {q : Nat} {G H : Signs q} (h : SubDAG G.graph H.graph) :
    signCount G ≤ signCount H := by
  rw [signCount_eq_dagSignCount, signCount_eq_dagSignCount]
  exact dagSignCount_mono h

/-! ### 2. Unique minimality of `minSignGraph` -/

theorem minSignGraph_respects {q : Nat} (F : System q) : Respects (minSignGraph F) F :=
  (respects_iff_hasSigns _ _).mpr ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem minSignGraph_le {q : Nat} {G : SignedDAG q} {F : System q} (h : Respects G F) :
    SubDAG (minSignGraph F) G :=
  (respects_iff_hasSigns G F).mp h

theorem minSigns_graph_eq {q : Nat} (F : System q) : (minSigns F).graph = minSignGraph F := by
  unfold Signs.graph minSigns minSignGraph
  congr 1 <;> funext i j <;> simp [decide_eq_true_eq]

/-- E2 (uniqueness): `minSignGraph F` is valid, contained in every valid graph,
is the unique minimum-cardinality valid graph, and simultaneously minimizes every
inclusion-monotone functional including `dagSignCount`, `canonicalWeight`, and `globalRank`. -/
theorem minSignGraph_unique_min {q : Nat} (F : System q) :
    Respects (minSignGraph F) F ∧
    (∀ G : SignedDAG q, Respects G F → SubDAG (minSignGraph F) G) ∧
    (∀ G : SignedDAG q, Respects G F → dagSignCount G ≤ dagSignCount (minSignGraph F) → G = minSignGraph F) ∧
    (∀ G : SignedDAG q, Respects G F → canonicalWeight (minSignGraph F) ≤ canonicalWeight G) ∧
    (∀ (G : SignedDAG q) (g : Transcript q → Bool), Respects G F →
      globalRank (minSignGraph F) g ≤ globalRank G g) ∧
    (∀ (μ : SignedDAG q → Nat), (∀ A B, SubDAG A B → μ A ≤ μ B) →
      ∀ G : SignedDAG q, Respects G F → μ (minSignGraph F) ≤ μ G) := by
  refine ⟨minSignGraph_respects F, fun G hG => minSignGraph_le hG, ?_, ?_, ?_, ?_⟩
  · intro G hG hc; exact (subDAG_eq_of_dagSignCount_le (minSignGraph_le hG) hc).symm
  · intro G hG; exact canonicalWeight_mono (minSignGraph_le hG)
  · intro G g hG; exact globalRank_mono (minSignGraph_le hG) g
  · intro μ hμ G hG; exact hμ _ _ (minSignGraph_le hG)

/-! ### 3. Triangular pair indexing and `FP_∥^{Σ₂ᴾ}` membership -/

private def tri (n : Nat) : Nat := n * (n - 1) / 2

private theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n := by
  unfold tri
  have h1 : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ m => simp [Nat.mul_succ, Nat.succ_mul]; omega
  simp only [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem two_mul_tri (n : Nat) : 2 * tri n = n * (n - 1) := by
  unfold tri
  have heven : Even (n * (n - 1)) := by
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by simp; ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by simp; ring⟩
  obtain ⟨k, hk⟩ := heven
  omega

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact le_rfl
    · rw [tri_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)

private theorem tri_lt_iff {q i j t : Nat} (hj : j < i) (_hi : i < q) :
    tri (t + 1) ≤ tri i + j ↔ t < i := by
  constructor
  · intro h
    by_contra hge
    have h1 : i + 1 ≤ t + 1 := by omega
    have h2 := tri_mono h1
    rw [tri_succ i] at h2
    omega
  · intro h
    exact (tri_mono (by omega : t + 1 ≤ i)).trans (Nat.le_add_right _ _)

private theorem sum_filter_lt (q i : Nat) (hi : i ≤ q) :
    (∑ t : Fin q, if t.val < i then 1 else 0) = i := by
  induction q generalizing i with
  | zero => simp; omega
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases h : i ≤ q
    · rw [ih i h, ite_eq_right (by omega), Nat.add_zero]
    · have heq : i = q + 1 := by omega
      subst heq
      have h1 : (∑ t : Fin q, if t.val < q + 1 then 1 else 0) = ∑ t : Fin q, if t.val < q then 1 else 0 :=
        Finset.sum_congr rfl fun t _ => by simp [t.isLt, show t.val < q + 1 by omega]
      rw [h1, ih q le_rfl, ite_eq_left (Nat.lt_succ_self q)]

private def decodeTri (q r : Nat) : Nat × Nat :=
  let i := ∑ t : Fin q, if tri (t.val + 1) ≤ r then 1 else 0
  (i, r - tri i)

private theorem decodeTri_spec {q i j : Nat} (hj : j < i) (hi : i < q) :
    decodeTri q (tri i + j) = (i, j) := by
  unfold decodeTri
  have hiEq : (∑ t : Fin q, if tri (t.val + 1) ≤ tri i + j then 1 else 0) = i := by
    rw [show (fun t : Fin q => if tri (t.val + 1) ≤ tri i + j then 1 else 0) =
        (fun t : Fin q => if t.val < i then 1 else 0) from
      funext fun t => by simp [tri_lt_iff hj hi]]
    exact sum_filter_lt q i hi.le
  simp [hiEq]

private theorem decodeTri_lt {q r : Nat} (hr : r < tri q) :
    (decodeTri q r).2 < (decodeTri q r).1 ∧ (decodeTri q r).1 < q := by
  induction q generalizing r with
  | zero => simp [tri] at hr
  | succ q ih =>
    rw [tri_succ] at hr
    by_cases h : r < tri q
    · have h1 := ih h
      have h2 : decodeTri (q + 1) r = decodeTri q r := by
        unfold decodeTri
        have hs : (∑ t : Fin (q + 1), if tri (t.val + 1) ≤ r then 1 else 0) =
            ∑ t : Fin q, if tri (t.val + 1) ≤ r then 1 else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ite_eq_right (by rw [tri_succ]; omega), Nat.add_zero]
        simp [hs]
      rw [h2]; exact ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
    · have heq : r = tri q + (r - tri q) := by omega
      rw [heq, decodeTri_spec (q := q + 1) (by omega) (Nat.lt_succ_self q)]
      exact ⟨by omega, Nat.lt_succ_self q⟩

/-- Combined `Σ₂ᴾ` single-sign oracle used for nonadaptive extraction:
`true :: rest ↦ SignExistsPos rest`, `false :: rest ↦ SignExistsNeg rest`. -/
theorem signExistsAny_in_sigmaTwo : InSigmaTwo SignExistsAny := by
  obtain ⟨px1, py1, φ1, hC1, h1⟩ := sigmaTwo_qbf posSign_in_sigmaTwo
  obtain ⟨px2, py2, φ2, hC2, h2⟩ := sigmaTwo_qbf negSign_in_sigmaTwo
  let px := px1 + px2
  let py := py1 + py2
  let test (bits : List Bool) (x : Transcript (px.eval bits.length))
      (y : Transcript (py.eval bits.length)) : Bool :=
    match bits with
    | true :: rest =>
      let hle : rest.length ≤ (true :: rest).length := by simp
      let x1 : Transcript (px1.eval rest.length) :=
        fun i => x (i.castLE ((nat_polynomial_eval_monotone px1 hle).trans (by simp [px])))
      let y1 : Transcript (py1.eval rest.length) :=
        fun i => y (i.castLE ((nat_polynomial_eval_monotone py1 hle).trans (by simp [py])))
      !((φ1 rest).eval (Fin.append x1 y1))
    | false :: rest =>
      let hle : rest.length ≤ (false :: rest).length := by simp
      let x2 : Transcript (px2.eval rest.length) :=
        fun i => x (i.castLE ((nat_polynomial_eval_monotone px2 hle).trans (by simp [px])))
      let y2 : Transcript (py2.eval rest.length) :=
        fun i => y (i.castLE ((nat_polynomial_eval_monotone py2 hle).trans (by simp [py])))
      !((φ2 rest).eval (Fin.append x2 y2))
    | [] => false
  refine UniformTwo.from_tests py px test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (px.eval bits.length) × Transcript (py.eval bits.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hb, hx⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    have hnon : Tests src (fun a => decide (0 < a.1.length)) := (Counts.constant src 0).lt hb.length
    have htag : Tests src (fun a => a.1.headD false) := hb.head
    have hrest : Writes src (fun a => a.1.drop 1) := hb.drop (Counts.constant src 1)
    let mkBranch (pxi pyi : Polynomial Nat)
        (φi : ∀ w, UnboundedFormula (Fin (pxi.eval w.length + pyi.eval w.length)))
        (hCi : Computes (fun w => encodeFormula (φi w))) :
        Tests src (fun a =>
          if h : pxi.eval (a.1.drop 1).length ≤ px.eval a.1.length ∧
                 pyi.eval (a.1.drop 1).length ≤ py.eval a.1.length then
            !((φi (a.1.drop 1)).eval (Fin.append (fun i => a.2.1 (i.castLE h.1))
              (fun i => a.2.2 (i.castLE h.2))))
          else false) := by
      have hpxi := hrest.length.eval pxi
      have hpyi := hrest.length.eval pyi
      let ok (a : D) := pxi.eval (a.1.drop 1).length ≤ px.eval a.1.length ∧
        pyi.eval (a.1.drop 1).length ≤ py.eval a.1.length
      refine Writes.decideCases (p := ok)
        (((hpxi.le (hb.length.eval px)).and (hpyi.le (hb.length.eval py))).same fun a => by simp [ok])
        ?_ ((Tests.fixed _ false).same fun a => by dsimp only; symm; split <;> [exact (a.2 ‹_›).elim; rfl])
      let sub : Subtype ok → D := Subtype.val
      have hpxs : Counts (fun a => src (sub a)) (fun a => pxi.eval (a.1.1.drop 1).length) := hpxi.reindex sub
      have hpys : Counts (fun a => src (sub a)) (fun a => pyi.eval (a.1.1.drop 1).length) := hpyi.reindex sub
      have hxs : Writes (fun a => src (sub a)) (fun a => List.ofFn a.1.2.1) := hx.reindex sub
      have hys : Writes (fun a => src (sub a)) (fun a => List.ofFn a.1.2.2) := hy.reindex sub
      have hrs : Writes (fun a => src (sub a)) (fun a => a.1.1.drop 1) := hrest.reindex sub
      have hx' : Writes _ (fun a : Subtype ok => List.ofFn (fun i => a.1.2.1 (i.castLE a.2.1))) :=
        (hxs.take hpxs).eq fun a => by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_ofFn, min_eq_left a.2.1]
          · intro k _ _; simp
      have hy' : Writes _ (fun a : Subtype ok => List.ofFn (fun i => a.1.2.2 (i.castLE a.2.2))) :=
        (hys.take hpys).eq fun a => by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_ofFn, min_eq_left a.2.2]
          · intro k _ _; simp
      have hcode : Writes _ (fun a : Subtype ok => encodeCircuit (BooleanCircuit.ofFormula (φi (a.1.1.drop 1)))) :=
        (((Writes.fixed _ (unary 1)).append (hpxs.add hpys).unary).append (hrs.map hCi)).eq fun a => by
          simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, List.append_assoc,
            List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil]
      have hxy := (hx'.append hy').eq fun a => (list_ofFn_finAppend _ _).symm
      exact (evalCircuit_tests (hpxs.add hpys) hxy hcode).not.same fun a => by
        have hrc := readCircuit_encode (BooleanCircuit.ofFormula (φi (a.1.1.drop 1))) []
        rw [List.append_nil] at hrc
        dsimp only [sub]
        rw [hrc]
        simp only [BooleanCircuit.eval_ofFormula]
        split_ifs with h
        · rfl
        · exact (h a.2).elim
    have b1 := mkBranch px1 py1 φ1 hC1
    have b2 := mkBranch px2 py2 φ2 hC2
    refine (hnon.and (htag.cond b1 b2)).same fun a => ?_
    obtain ⟨bits, xa, ya⟩ := a
    cases bits with
    | nil => simp [test]
    | cons b rest =>
      have hle : rest.length ≤ (b :: rest).length := by simp
      have h1x : px1.eval rest.length ≤ px.eval (b :: rest).length :=
        (nat_polynomial_eval_monotone px1 hle).trans (by simp [px])
      have h1y : py1.eval rest.length ≤ py.eval (b :: rest).length :=
        (nat_polynomial_eval_monotone py1 hle).trans (by simp [py])
      have h2x : px2.eval rest.length ≤ px.eval (b :: rest).length :=
        (nat_polynomial_eval_monotone px2 hle).trans (by simp [px])
      have h2y : py2.eval rest.length ≤ py.eval (b :: rest).length :=
        (nat_polynomial_eval_monotone py2 hle).trans (by simp [py])
      cases b with
      | true =>
        dsimp only [test, List.headD_cons, List.drop_succ_cons, List.drop_zero,
          List.length_cons, Nat.zero_lt_succ, decide_true, Bool.true_and, ↓reduceIte]
        have hx' : px1.eval rest.length ≤ px.eval (rest.length + 1) := h1x
        have hy' : py1.eval rest.length ≤ py.eval (rest.length + 1) := h1y
        exact dite_eq_left ⟨hx', hy'⟩
      | false =>
        dsimp only [test, List.headD_cons, List.drop_succ_cons, List.drop_zero,
          List.length_cons, Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have hx' : px2.eval rest.length ≤ px.eval (rest.length + 1) := h2x
        have hy' : py2.eval rest.length ≤ py.eval (rest.length + 1) := h2y
        exact dite_eq_left ⟨hx', hy'⟩
  · intro bits
    cases bits with
    | nil => simp [SignExistsAny, test]
    | cons b rest =>
      have hle : rest.length ≤ (b :: rest).length := by simp
      have helper : ∀ (pxi pyi : Polynomial Nat)
          (φi : ∀ w, UnboundedFormula (Fin (pxi.eval w.length + pyi.eval w.length)))
          (hxle : pxi.eval rest.length ≤ px.eval (b :: rest).length)
          (hyle : pyi.eval rest.length ≤ py.eval (b :: rest).length),
          (∃ x : Transcript (pxi.eval rest.length), ∀ y : Transcript (pyi.eval rest.length),
            (φi rest).eval (Fin.append x y) = false) ↔
          ∃ x : Transcript (px.eval (b :: rest).length), ∀ y : Transcript (py.eval (b :: rest).length),
            !((φi rest).eval (Fin.append (fun i => x (i.castLE hxle)) (fun i => y (i.castLE hyle)))) = true := by
        intro pxi pyi φi hxle hyle
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨fun i => if h : i.val < pxi.eval rest.length then x ⟨i.val, h⟩ else false, fun y => ?_⟩
          simp only [Bool.not_eq_true']
          rw [← hx (fun i => y (i.castLE hyle))]
          apply congrArg (φi rest).eval
          funext i; by_cases h : i.val < pxi.eval rest.length
          · simp [Fin.append, Fin.addCases, h]; rfl
          · simp [Fin.append, Fin.addCases, h]
        · rintro ⟨x, hx⟩
          refine ⟨fun i => x (i.castLE hxle), fun y => ?_⟩
          have h := hx (fun i => if h : i.val < pyi.eval rest.length then y ⟨i.val, h⟩ else false)
          simp only [Bool.not_eq_true'] at h
          rw [← h]
          apply congrArg (φi rest).eval
          funext i; by_cases h : i.val < pxi.eval rest.length
          · simp [Fin.append, Fin.addCases, h]
          · simp [Fin.append, Fin.addCases, h, show i.val - pxi.eval rest.length < pyi.eval rest.length by omega]; rfl
      cases b with
      | true =>
        exact (h1 rest).trans (helper px1 py1 φ1
          ((nat_polynomial_eval_monotone px1 hle).trans (by simp [px]))
          ((nat_polynomial_eval_monotone py1 hle).trans (by simp [py])))
      | false =>
        exact (h2 rest).trans (helper px2 py2 φ2
          ((nat_polynomial_eval_monotone px2 hle).trans (by simp [px]))
          ((nat_polynomial_eval_monotone py2 hle).trans (by simp [py])))

/-- E2 (membership with exact `q * (q - 1)` parallel query count on valid systems). -/
theorem extractMinGraph_parallel_queries :
    ∃ (gen post : Generator), ∀ w : List Bool,
      ∃ qs : List (List Bool),
        gen.generate w = frameWords qs ∧
        minGraphBits w = post.generate (frame w (qs.map (characteristic SignExistsAny))) ∧
        (∀ F : RawSystem, w = F.encode → qs.length = minGraphQueryCount F) := by
  let idW := Writes.input (id : List Bool → List Bool)
  have hvalid := isValidRawSystem_tests idW
  let qRaw := fun w : List Bool => if (RawSystem.decode w).isSome then (indexOnes.apply false w).length else 0
  have hqRaw : Counts id qRaw := (hvalid.weight idW.ones).same fun w => by simp [qRaw]
  let nQ := fun w : List Bool => qRaw w * (qRaw w - 1)
  have hnQ : Counts id nQ := hqRaw.mul (hqRaw.sub (Counts.constant id 1))
  have hrowQ := hqRaw.row nQ
  have hcol := Counts.column id nQ
  have hr := hcol.div (Counts.constant _ 2)
  have hisPos : Tests (rowInput id nQ) (fun z => decide (z.2.val % 2 = 0)) :=
    (hcol.mod (Counts.constant _ 2)).equal (Counts.constant _ 0)
  have hinner : Tests (rowInput (rowInput id nQ) (fun z => qRaw z.1))
      (fun u => decide (tri (u.2.val + 1) ≤ u.1.2.val / 2)) := by
    have ht := Counts.column (rowInput id nQ) (fun z => qRaw z.1)
    have htri := ((ht.add (Counts.constant _ 1)).mul ht).div (Counts.constant _ 2)
    exact (htri.le (hr.row (fun z => qRaw z.1))).same fun u => by simp [tri]
  have hiVal : Counts (rowInput id nQ) (fun z => (decodeTri (qRaw z.1) (z.2.val / 2)).1) :=
    (hrowQ.filter (fun z t => decide (tri (t.val + 1) ≤ z.2.val / 2)) hinner).same fun z => by
      simp [decodeTri]
  have htriI : Counts (rowInput id nQ) (fun z => tri (decodeTri (qRaw z.1) (z.2.val / 2)).1) :=
    (hiVal.mul (hiVal.sub (Counts.constant _ 1))).div (Counts.constant _ 2)
  have hjVal : Counts (rowInput id nQ) (fun z => (decodeTri (qRaw z.1) (z.2.val / 2)).2) :=
    hr.sub htriI
  let queryOf (w : List Bool) (slot : Fin (nQ w)) : List Bool :=
    let ij := decodeTri (qRaw w) (slot.val / 2)
    decide (slot.val % 2 = 0) :: frame w (unary ij.1 ++ unary ij.2)
  have hqW : Writes (rowInput id nQ) (fun z => queryOf z.1 z.2) :=
    hisPos.append (mkFrame (idW.row nQ) (hiVal.unary.append hjVal.unary))
  obtain ⟨gen, hgen⟩ := frameWords_writes hnQ queryOf hqW
  -- Post-processor on `u` (which equals `frame w replies` on valid calls).
  have hlenU := idW.ones
  have hwU := (idW.drop (hlenU.add (Counts.constant id 1))).take hlenU
  have hrepU := (idW.drop (hlenU.add (Counts.constant id 1))).drop hlenU
  have hvalU := isValidRawSystem_tests hwU
  let qU (u : List Bool) : Nat :=
    let l := (indexOnes.apply false u).length
    let w := (u.drop (l + 1)).take l
    if (RawSystem.decode w).isSome then (indexOnes.apply false w).length else 0
  have hqU : Counts id qU := (hvalU.weight hwU.ones).same fun u => by simp [qU]
  let qU2 := fun u => qU u * qU u
  have pcol := Counts.column id qU2
  have prq := hqU.row qU2
  have prep := hrepU.row qU2
  have pi := pcol.div prq
  have pj := pcol.mod prq
  have plt := pj.lt pi
  have ptri := (pi.mul (pi.sub (Counts.constant _ 1))).div (Counts.constant _ 2)
  have pbase := (Counts.constant _ 2).mul (ptri.add pj)
  let mkSign (u : List Bool) (isPos : Bool) : List Bool :=
    let l := (indexOnes.apply false u).length
    let rep := (u.drop (l + 1)).drop l
    List.ofFn fun s : Fin (qU u * qU u) =>
      let ij := finProdFinEquiv.symm s
      if ij.2.val < ij.1.val then
        rep[2 * (tri ij.1.val + ij.2.val) + if isPos then 0 else 1]?.getD false
      else false
  have hposW : Writes id (fun u => mkSign u true) :=
    Writes.digits (hqU.mul hqU) _
      ((plt.and (prep.bit (pbase.add (Counts.constant _ 0)))).same fun z => by
        dsimp only [Bool.and_eq_true, decide_eq_true_eq]
        have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / qU z.1 := rfl
        have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % qU z.1 := rfl
        rw [h1, h2]; by_cases h : z.2.val % qU z.1 < z.2.val / qU z.1 <;> simp [h, tri])
  have hnegW : Writes id (fun u => mkSign u false) :=
    Writes.digits (hqU.mul hqU) _
      ((plt.and (prep.bit (pbase.add (Counts.constant _ 1)))).same fun z => by
        dsimp only [Bool.and_eq_true, decide_eq_true_eq]
        have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / qU z.1 := rfl
        have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % qU z.1 := rfl
        rw [h1, h2]; by_cases h : z.2.val % qU z.1 < z.2.val / qU z.1 <;> simp [h, tri])
  obtain ⟨post, hpost⟩ := hposW.append hnegW
  refine ⟨gen, post, fun w => ⟨List.ofFn (queryOf w), hgen w, ?_, ?_⟩⟩
  · have hframe (r : List Bool) :
        let l := (indexOnes.apply false (frame w r)).length
        ((frame w r).drop (l + 1)).take l = w ∧ ((frame w r).drop (l + 1)).drop l = r := by
      simp [frame, List.append_assoc, first_ones, List.drop_left' (unary_length _)]
    have hpe : post.generate (frame w ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))) =
        mkSign (frame w ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))) true ++
        mkSign (frame w ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))) false :=
      hpost _
    rw [hpe]
    simp only [minGraphBits]
    cases hdec : RawSystem.decode w with
    | none =>
      have hf1 := (hframe ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))).1
      have hqz : qU (frame w ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))) = 0 := by
        dsimp only [qU]; rw [hf1, hdec]; rfl
      simp only [mkSign, hqz, Nat.mul_zero, List.ofFn_zero, List.append_nil]
    | some F =>
      have hwE : w = F.encode := rawSystem_decode_exact hdec
      have hqE : qRaw w = F.q := by
        simp only [qRaw, hdec, Option.isSome_some, ↓reduceIte]
        rw [hwE, RawSystem.encode, List.append_assoc, first_ones, List.length_replicate]
      have hqUE : qU (frame w ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))) = F.q := by
        simp only [qU, (hframe _).1]; exact hqE
      have hlen : nQ w = F.q * (F.q - 1) := by simp [nQ, hqE]
      have hrepEq : ∀ (i j : Nat) (hji : j < i) (hiq : i < F.q) (b : Bool),
          let idx := 2 * (tri i + j) + if b then 0 else 1
          ((List.ofFn (queryOf w)).map (characteristic SignExistsAny))[idx]?.getD false =
            if b then @decide (HasPosSign F.system ⟨i, hiq⟩ ⟨j, hji⟩) (Classical.propDecidable _)
            else @decide (HasNegSign F.system ⟨i, hiq⟩ ⟨j, hji⟩) (Classical.propDecidable _) := by
        intro i j hji hiq b idx
        have htr : tri i + j < tri F.q := by
          have := tri_mono (Nat.succ_le_of_lt hiq); rw [tri_succ] at this; omega
        have h2t := two_mul_tri F.q
        have hidx : idx < nQ w := by rw [hlen]; dsimp only [idx]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        rw [List.getElem?_eq_getElem (by simpa using hidx)]
        simp only [Option.getD_some, List.getElem_map, List.getElem_ofFn, queryOf]
        have hdiv : idx / 2 = tri i + j := by dsimp only [idx]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hmod : decide (idx % 2 = 0) = b := by
          dsimp only [idx]; cases b
          · exact decide_eq_false (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          · exact decide_eq_true (by simp only [↓reduceIte]; omega)
        rw [hdiv, hmod, hqE, decodeTri_spec hji hiq, hwE]
        cases b with
        | true =>
          change characteristic SignExistsPos (encodeSignQuery F i j) = _
          apply Bool.eq_iff_iff.mpr
          have hc : characteristic SignExistsPos (encodeSignQuery F i j) = true ↔ SignExistsPos (encodeSignQuery F i j) := by
            simp only [characteristic, decide_eq_true_eq]
          rw [hc, show encodeSignQuery F i j = encodeSignQuery F (⟨i, hiq⟩ : Fin F.q).val (⟨j, hji⟩ : Fin i).val from rfl,
            SignExistsPos, decodeSignQuery_encode F ⟨i, hiq⟩ ⟨j, hji⟩]
          simp
        | false =>
          change characteristic SignExistsNeg (encodeSignQuery F i j) = _
          apply Bool.eq_iff_iff.mpr
          have hc : characteristic SignExistsNeg (encodeSignQuery F i j) = true ↔ SignExistsNeg (encodeSignQuery F i j) := by
            simp only [characteristic, decide_eq_true_eq]
          rw [hc, show encodeSignQuery F i j = encodeSignQuery F (⟨i, hiq⟩ : Fin F.q).val (⟨j, hji⟩ : Fin i).val from rfl,
            SignExistsNeg, decodeSignQuery_encode F ⟨i, hiq⟩ ⟨j, hji⟩]
          simp
      let reps := (List.ofFn (queryOf w)).map (characteristic SignExistsAny)
      have hf2 : let l := (indexOnes.apply false (frame w reps)).length
          ((frame w reps).drop (l + 1)).drop l = reps := (hframe reps).2
      have hqUE' : qU (frame w reps) = F.q := hqUE
      change encodeSigns (minSigns F.system) = mkSign (frame w reps) true ++ mkSign (frame w reps) false
      unfold encodeSigns encodeSign encodeTable
      apply congrArg₂ List.append
      · apply List.ext_getElem
        · simp only [mkSign, List.length_ofFn, hqUE']
        · intro s hs1 hs2
          simp only [mkSign, hf2, List.getElem_ofFn, minSigns]
          have h1 : (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).1.val = s / F.q := by
            change s / qU (frame w reps) = s / F.q; rw [hqUE']
          have h2 : (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).2.val = s % F.q := by
            change s % qU (frame w reps) = s % F.q; rw [hqUE']
          let ij := finProdFinEquiv.symm (⟨s, by simpa using hs1⟩ : Fin (F.q * F.q))
          have h3 : ij.1.val = s / F.q := rfl
          have h4 : ij.2.val = s % F.q := rfl
          by_cases hlt : ij.2.val < ij.1.val
          · have hlt' : (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).2.val <
                (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).1.val := by omega
            change (if h : ij.2.val < ij.1.val then _ else false) = if _ < _ then _ else false
            rw [dite_eq_left hlt, ite_eq_left hlt', h1, h2, ← h3, ← h4]
            exact (hrepEq ij.1.val ij.2.val hlt ij.1.isLt true).symm
          · have hlt' : ¬ (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).2.val <
                (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).1.val := by omega
            change (if h : ij.2.val < ij.1.val then _ else false) = if _ < _ then _ else false
            rw [dite_eq_right hlt, ite_eq_right hlt']
      · apply List.ext_getElem
        · simp only [mkSign, List.length_ofFn, hqUE']
        · intro s hs1 hs2
          simp only [mkSign, hf2, List.getElem_ofFn, minSigns]
          have h1 : (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).1.val = s / F.q := by
            change s / qU (frame w reps) = s / F.q; rw [hqUE']
          have h2 : (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).2.val = s % F.q := by
            change s % qU (frame w reps) = s % F.q; rw [hqUE']
          let ij := finProdFinEquiv.symm (⟨s, by simpa using hs1⟩ : Fin (F.q * F.q))
          have h3 : ij.1.val = s / F.q := rfl
          have h4 : ij.2.val = s % F.q := rfl
          by_cases hlt : ij.2.val < ij.1.val
          · have hlt' : (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).2.val <
                (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).1.val := by omega
            change (if h : ij.2.val < ij.1.val then _ else false) = if _ < _ then _ else false
            rw [dite_eq_left hlt, ite_eq_left hlt', h1, h2, ← h3, ← h4]
            exact (hrepEq ij.1.val ij.2.val hlt ij.1.isLt false).symm
          · have hlt' : ¬ (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).2.val <
                (finProdFinEquiv.symm (⟨s, by simpa [mkSign] using hs2⟩ : Fin (qU (frame w reps) * qU (frame w reps)))).1.val := by omega
            change (if h : ij.2.val < ij.1.val then _ else false) = if _ < _ then _ else false
            rw [dite_eq_right hlt, ite_eq_right hlt']
  · intro F hw
    rw [hw]
    simp only [List.length_ofFn, nQ, minGraphQueryCount, qRaw, rawSystem_decode_encode,
      Option.isSome_some, ↓reduceIte]
    simp only [RawSystem.encode, List.append_assoc, first_ones, List.length_replicate]

theorem extractMinGraph_in_FPParallelSigmaTwo : InFPParallelSigmaTwo minGraphBits := by
  obtain ⟨gen, post, h⟩ := extractMinGraph_parallel_queries
  exact ⟨SignExistsAny, signExistsAny_in_sigmaTwo, gen, post, fun w =>
    let ⟨qs, h1, h2, _⟩ := h w; ⟨qs, h1, h2⟩⟩

/-! ### 4. `FP_∥^{Σ₂ᴾ}` metric-reduction hardness of `minGraphBits` -/

private def packedBatchRaw (px py : Polynomial Nat)
    (φ : ∀ u : List Bool, UnboundedFormula (Fin (px.eval u.length + py.eval u.length)))
    (batch : List Bool) : RawSystem :=
  let k := (indexOnes.apply false batch).length
  let M := maxFin (fun r : Fin k => (nthFrameWord batch r.val).length)
  let xPad := px.eval M
  let yPad := py.eval M
  let B := xPad + 2
  { q := k * B
    witnessBits := yPad
    verify := fun idx =>
      let r := idx.val / B
      let off := idx.val % B
      if h : r < k ∧ off = xPad + 1 then
        let u := nthFrameWord batch r
        have hu : u.length ≤ M := maxFin_ge (fun r' : Fin k => (nthFrameWord batch r'.val).length) ⟨r, h.1⟩
        have hpx : px.eval u.length ≤ xPad := nat_polynomial_eval_monotone px hu
        have hpy : py.eval u.length ≤ yPad := nat_polynomial_eval_monotone py hu
        have hidx : idx.val = r * B + off := by
          have := Nat.div_add_mod idx.val B; dsimp [r, off]; rw [Nat.mul_comm] at this; omega
        let ctrl : UnboundedFormula (Fin (idx.val + yPad)) := .input ⟨r * B, by omega⟩
        let body : UnboundedFormula (Fin (idx.val + yPad)) :=
          (φ u).renameInputs fun a =>
            if ha : a.val < px.eval u.length then ⟨r * B + 1 + a.val, by omega⟩
            else ⟨idx.val + (a.val - px.eval u.length), by omega⟩
        BooleanCircuit.ofFormula (ctrl.either body)
      else
        BooleanCircuit.constant (idx.val + yPad) true }

private theorem packedBatchRaw_writes {A : Type} {s batch : A → List Bool}
    (hb : Writes s batch) (px py : Polynomial Nat)
    (φ : ∀ u : List Bool, UnboundedFormula (Fin (px.eval u.length + py.eval u.length)))
    (hφ : Computes (fun u => encodeFormula (φ u))) :
    Writes s (fun a => (packedBatchRaw px py φ (batch a)).encode) := by
  let k := fun a => (indexOnes.apply false (batch a)).length
  have hk : Counts s k := hb.ones
  let uAt (a : A) (r : Fin (k a)) := nthFrameWord (batch a) r.val
  have huAt : Writes (rowInput s k) (fun z => uAt z.1 z.2) :=
    nthFrameWord_writes (hb.row k) (Counts.column s k)
  let M := fun a => maxFin (fun r : Fin (k a) => (nthFrameWord (batch a) r.val).length)
  have hM : Counts s M := maxFin_counts hk _ huAt.length
  let xPad := fun a => px.eval (M a)
  let yPad := fun a => py.eval (M a)
  let B := fun a => xPad a + 2
  let q := fun a => k a * B a
  have hxPad : Counts s xPad := hM.eval px
  have hyPad : Counts s yPad := hM.eval py
  have hB : Counts s B := hxPad.add (Counts.constant s 2)
  have hq : Counts s q := hk.mul hB
  refine rawSystem_encode_writes hq hyPad (fun a i => (packedBatchRaw px py φ (batch a)).verify i) ?_
  have col := Counts.column s q
  have rk := hk.row q
  have rxPad := hxPad.row q
  have ryPad := hyPad.row q
  have rB := hB.row q
  have rb := hb.row q
  have r := col.div rB
  have off := col.mod rB
  have hisT := (r.lt rk).and (off.equal (rxPad.add (Counts.constant _ 1)))
  have hu := nthFrameWord_writes rb r
  have hpxu := hu.length.eval px
  have hphi := hu.map hφ
  let mapFn (z : Rows q) (a : Nat) : Nat :=
    if a < px.eval (nthFrameWord (batch z.1) (z.2.val / B z.1)).length then
      (z.2.val / B z.1) * B z.1 + 1 + a
    else
      z.2.val + (a - px.eval (nthFrameWord (batch z.1) (z.2.val / B z.1)).length)
  have hmap : MapIndex (rowInput s q) mapFn := by
    intro X t f hf idx hidx
    have hc := col.pull f hf
    have hrB := rB.pull f hf
    have hr := hc.div hrB
    have hpx := hpxu.pull f hf
    have hcond := hidx.lt hpx
    have h1 := ((hr.mul hrB).add (Counts.constant t 1)).add hidx
    have h2 := hc.add (hidx.sub hpx)
    exact ((hcond.weight h1).add (hcond.not.weight h2)).same fun x => by
      dsimp only [mapFn]; split_ifs <;> simp at * <;> omega
  have hrew := Rewire.writer hmap hphi
  have hctrl := (Writes.fixed _ [false, true, false]).append (r.mul rB).unary
  have hhdr := (Writes.fixed _ (unary 1)).append (col.add ryPad).unary
  have htarget := hhdr.append ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (hctrl.append hrew))
  have hconst := hhdr.append (Writes.fixed _ [false, false, true])
  refine (Writes.branch hisT htarget hconst).eq fun z => ?_
  have hcond : (z.2.val / B z.1 < k z.1 ∧ z.2.val % B z.1 = xPad z.1 + 1) ↔
      (decide (z.2.val / B z.1 < k z.1) && decide (z.2.val % B z.1 = xPad z.1 + 1)) = true := by simp
  by_cases h : z.2.val / B z.1 < k z.1 ∧ z.2.val % B z.1 = xPad z.1 + 1
  · have hbt : (decide (z.2.val / B z.1 < k z.1) && decide (z.2.val % B z.1 = xPad z.1 + 1)) = true := hcond.mp h
    change (if (decide (z.2.val / B z.1 < k z.1) && decide (z.2.val % B z.1 = xPad z.1 + 1)) = true then _ else _) = _
    rw [ite_eq_left hbt]
    have hv : (packedBatchRaw px py φ (batch z.1)).verify z.2 =
        BooleanCircuit.ofFormula
          ((UnboundedFormula.input ⟨(z.2.val / B z.1) * B z.1, by
              have hdiv : z.2.val = (z.2.val / B z.1) * B z.1 + z.2.val % B z.1 := by
                have := Nat.div_add_mod z.2.val (B z.1); rw [Nat.mul_comm] at this; omega
              omega⟩ : UnboundedFormula (Fin (z.2.val + yPad z.1))).either
           ((φ (nthFrameWord (batch z.1) (z.2.val / B z.1))).renameInputs fun a =>
              if ha : a.val < px.eval (nthFrameWord (batch z.1) (z.2.val / B z.1)).length then
                ⟨(z.2.val / B z.1) * B z.1 + 1 + a.val, by
                  have hu := maxFin_ge (fun r' : Fin (k z.1) => (nthFrameWord (batch z.1) r'.val).length) ⟨z.2.val / B z.1, h.1⟩
                  have hpx := nat_polynomial_eval_monotone px hu
                  have hdiv : z.2.val = (z.2.val / B z.1) * B z.1 + z.2.val % B z.1 := by
                    have := Nat.div_add_mod z.2.val (B z.1); rw [Nat.mul_comm] at this; omega
                  have := h.2; dsimp [xPad, M] at *; omega⟩
              else
                ⟨z.2.val + (a.val - px.eval (nthFrameWord (batch z.1) (z.2.val / B z.1)).length), by
                  have hu := maxFin_ge (fun r' : Fin (k z.1) => (nthFrameWord (batch z.1) r'.val).length) ⟨z.2.val / B z.1, h.1⟩
                  have hpy := nat_polynomial_eval_monotone py hu
                  have := a.isLt; dsimp [yPad, M] at *; omega⟩)) := by
      dsimp only [packedBatchRaw]; exact dite_eq_left h
    rw [hv]
    have hrewEq : Rewire.run (mapFn z) .tag
        (encodeFormula (φ (nthFrameWord (batch z.1) (z.2.val / B z.1)))) =
        encodeFormula ((φ (nthFrameWord (batch z.1) (z.2.val / B z.1))).renameInputs fun a =>
          if ha : a.val < px.eval (nthFrameWord (batch z.1) (z.2.val / B z.1)).length then
            (⟨(z.2.val / B z.1) * B z.1 + 1 + a.val, by
              have hu := maxFin_ge (fun r' : Fin (k z.1) => (nthFrameWord (batch z.1) r'.val).length) ⟨z.2.val / B z.1, h.1⟩
              have hpx := nat_polynomial_eval_monotone px hu
              have hdiv : z.2.val = (z.2.val / B z.1) * B z.1 + z.2.val % B z.1 := by
                have := Nat.div_add_mod z.2.val (B z.1); rw [Nat.mul_comm] at this; omega
              have := h.2; dsimp [xPad, M] at *; omega⟩ : Fin (z.2.val + yPad z.1))
          else
            ⟨z.2.val + (a.val - px.eval (nthFrameWord (batch z.1) (z.2.val / B z.1)).length), by
              have hu := maxFin_ge (fun r' : Fin (k z.1) => (nthFrameWord (batch z.1) r'.val).length) ⟨z.2.val / B z.1, h.1⟩
              have hpy := nat_polynomial_eval_monotone py hu
              have := a.isLt; dsimp [yPad, M] at *; omega⟩) := by
      rw [← code_fin, ← List.append_nil (code Fin.val _), Rewire.run_code]
      simp only [Rewire.run, List.append_nil, ← code_fin, code_rename]
      congr 1; funext a; dsimp only [Function.comp_def, mapFn]; split_ifs <;> rfl
    rw [hrewEq]
    simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, UnboundedFormula.either,
      encodeFormula, List.append_assoc, List.finRange_succ]
  · have hbf : (decide (z.2.val / B z.1 < k z.1) && decide (z.2.val % B z.1 = xPad z.1 + 1)) = false :=
      Bool.eq_false_iff.mpr fun ht => h (hcond.mpr ht)
    change (if (decide (z.2.val / B z.1 < k z.1) && decide (z.2.val % B z.1 = xPad z.1 + 1)) = true then _ else _) = _
    rw [ite_eq_right (by rw [hbf]; exact Bool.false_ne_true)]
    have hv : (packedBatchRaw px py φ (batch z.1)).verify z.2 = BooleanCircuit.constant (z.2.val + yPad z.1) true := by
      dsimp only [packedBatchRaw]; exact dite_eq_right h
    rw [hv]
    simp [encodeCircuit, encodeFields, BooleanCircuit.constant, BooleanCircuit.ofFormula,
      encodeFormula, List.append_assoc, List.finRange_succ]

theorem extractMinGraph_FPParallelSigmaTwo_hard {f : List Bool → List Bool}
    (hf : InFPParallelSigmaTwo f) : MetricReduces f minGraphBits := by
  obtain ⟨O, hO, gen, post, hspec⟩ := hf
  obtain ⟨px, py, φ, hφ, hiff⟩ := sigmaTwo_qbf hO
  let idW := Writes.input (id : List Bool → List Bool)
  obtain ⟨pre, hpre⟩ := packedBatchRaw_writes (idW.map ⟨gen, rfl⟩) px py φ hφ
  -- Build post-processor on `frame w reply`.
  have hl := idW.ones
  have hw := (idW.drop (hl.add (Counts.constant id 1))).take hl
  have hrep := (idW.drop (hl.add (Counts.constant id 1))).drop hl
  have hbat := hw.map ⟨gen, rfl⟩
  let k (u : List Bool) :=
    let l := (indexOnes.apply false u).length
    (indexOnes.apply false (gen.generate ((u.drop (l + 1)).take l))).length
  have hk : Counts id k := hbat.ones
  have huAt := nthFrameWord_writes (hbat.row k) (Counts.column id k)
  let M (u : List Bool) :=
    let l := (indexOnes.apply false u).length
    let b := gen.generate ((u.drop (l + 1)).take l)
    maxFin (fun r : Fin (k u) => (nthFrameWord b r.val).length)
  have hM : Counts id M := maxFin_counts hk _ huAt.length
  have hxPad := hM.eval px
  have hB := hxPad.add (Counts.constant id 2)
  have hq := hk.mul hB
  have rcol := Counts.column id k
  have rB := hB.row k
  have rq := hq.row k
  have rxPad := hxPad.row k
  have rctrl := rcol.mul rB
  have rtgt := rctrl.add (rxPad.add (Counts.constant _ 1))
  have hreplies : Writes id (fun u =>
      let l := (indexOnes.apply false u).length
      let rep := (u.drop (l + 1)).drop l
      let B := px.eval (M u) + 2
      let q := k u * B
      List.ofFn fun r : Fin (k u) => rep[q * (r.val * B + (px.eval (M u) + 1)) + r.val * B]?.getD false) :=
    Writes.digits hk _ ((hrep.row k).bit ((rq.mul rtgt).add rctrl))
  obtain ⟨post', hpost'⟩ := (mkFrame hw hreplies).map ⟨post, rfl⟩
  refine ⟨pre, post', fun w => ?_⟩
  obtain ⟨qs, hqs, hfw⟩ := hspec w
  have hprew : pre.generate w = (packedBatchRaw px py φ (gen.generate w)).encode := hpre w
  rw [hprew, minGraphBits, rawSystem_decode_encode]
  dsimp only
  let F := packedBatchRaw px py φ (gen.generate w)
  have hpe := hpost' (frame w (encodeSigns (minSigns F.system)))
  dsimp only [id] at hpe
  change f w = post'.generate (frame w (encodeSigns (minSigns F.system)))
  rw [hpe]
  have hframe :
      let l := (indexOnes.apply false (frame w (encodeSigns (minSigns F.system)))).length
      ((frame w (encodeSigns (minSigns F.system))).drop (l + 1)).take l = w ∧
      ((frame w (encodeSigns (minSigns F.system))).drop (l + 1)).drop l = encodeSigns (minSigns F.system) := by
    simp [frame, List.append_assoc, first_ones, List.drop_left' (unary_length _)]
  have hkeq : k (frame w (encodeSigns (minSigns F.system))) = qs.length := by
    simp [k, hframe.1, hqs, frameWords, first_ones]
  have hrepEq :
      (let l := (indexOnes.apply false (frame w (encodeSigns (minSigns F.system)))).length
       let rep := ((frame w (encodeSigns (minSigns F.system))).drop (l + 1)).drop l
       let B := px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 2
       let q := k (frame w (encodeSigns (minSigns F.system))) * B
       List.ofFn fun r : Fin (k (frame w (encodeSigns (minSigns F.system)))) =>
         rep[q * (r.val * B + (px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 1)) + r.val * B]?.getD false) =
      qs.map (characteristic O) := by
    let B := px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 2
    have hk1 : k (frame w (encodeSigns (minSigns F.system))) = (indexOnes.apply false (gen.generate w)).length := by
      dsimp only [k]; rw [hframe.1]
    have hMeq : M (frame w (encodeSigns (minSigns F.system))) =
        maxFin (fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
          (nthFrameWord (gen.generate w) r.val).length) := by
      dsimp only [M]; rw [hframe.1]
      have aux : ∀ (m n : Nat) (e : m = n),
          maxFin (fun r : Fin m => (nthFrameWord (gen.generate w) r.val).length) =
          maxFin (fun r : Fin n => (nthFrameWord (gen.generate w) r.val).length) := by
        rintro _ _ rfl; rfl
      exact aux _ _ hk1
    have hFeq : F.q = k (frame w (encodeSigns (minSigns F.system))) * B :=
      congrArg₂ (· * ·) hk1.symm (congrArg (fun m => px.eval m + 2) hMeq.symm)
    apply List.ext_getElem
    · simp [hkeq]
    · intro r hr1 hr2
      simp only [hframe.2, List.getElem_ofFn, List.getElem_map]
      have hrlt : r < qs.length := by simpa using hr2
      have hru : nthFrameWord (gen.generate w) r = qs[r] := by rw [hqs, nthFrameWord_eq r hrlt]
      have hBpos : 0 < B := by omega
      have htl : r * B + (px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 1) < F.q := by
        have h1 : (r + 1) * B ≤ k (frame w (encodeSigns (minSigns F.system))) * B :=
          Nat.mul_le_mul_right B (by omega)
        have h2 : r * B + (px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 1) < (r + 1) * B := by
          linarith [Nat.succ_mul r B, show B = px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 2 from rfl]
        exact Nat.lt_of_lt_of_le h2 (h1.trans hFeq.ge)
      have hcl : r * B < r * B + (px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 1) := by omega
      let ti : Fin F.q := ⟨r * B + (px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 1), htl⟩
      let ci : Fin ti.val := ⟨r * B, hcl⟩
      have hread := congrArg (fun S => S.positive ti ci) (show readSigns F.q (encodeSigns (minSigns F.system)) = minSigns F.system by
        simpa using readSigns_encode (minSigns F.system) [])
      have hbit : (encodeSigns (minSigns F.system))[F.q * ti.val + ci.val]?.getD false =
          (minSigns F.system).positive ti ci := by
        rw [← hread]
        simp only [readSigns, readSign, readTable, List.getD_eq_getElem?_getD, finProdFinEquiv]
        dsimp [ti, ci]; rw [Nat.mul_comm, Nat.add_comm]
      have hbit' : (encodeSigns (minSigns F.system))[(k (frame w (encodeSigns (minSigns F.system))) * B) * ti.val + ci.val]?.getD false =
          (minSigns F.system).positive ti ci :=
        (congrArg (fun n => (encodeSigns (minSigns F.system))[n * ti.val + ci.val]?.getD false) hFeq.symm).trans hbit
      change (encodeSigns (minSigns F.system))[(k _ * B) * ti.val + ci.val]?.getD false = characteristic O qs[r]
      rw [hbit']
      apply Bool.eq_iff_iff.mpr
      have hlhs : (minSigns F.system).positive ti ci = true ↔ HasPosSign F.system ti ci := by
        simp only [minSigns, decide_eq_true_eq]
      have hrhs : characteristic O qs[r] = true ↔ O qs[r] := by
        simp only [characteristic, decide_eq_true_eq]
      rw [hlhs, hrhs, hiff qs[r]]
      dsimp only [HasPosSign, RawSystem.system]
      have hdiv : ti.val / B = r := by
        dsimp [ti]
        rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by simp [B])]; omega
      have hmod : ti.val % B = px.eval (M (frame w (encodeSigns (minSigns F.system)))) + 1 := by
        dsimp [ti]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by simp [B])]
      have hkk : ti.val / B < (indexOnes.apply false (gen.generate w)).length := by
        rw [hdiv, ← hk1]; omega
      have hrk : r < (indexOnes.apply false (gen.generate w)).length := by rwa [← hdiv]
      have huLen : qs[r].length ≤ maxFin (fun r' : Fin (indexOnes.apply false (gen.generate w)).length =>
          (nthFrameWord (gen.generate w) r'.val).length) := by
        rw [← hru]
        exact maxFin_ge (fun r' : Fin (indexOnes.apply false (gen.generate w)).length =>
          (nthFrameWord (gen.generate w) r'.val).length) ⟨r, hrk⟩
      have hpxLe : px.eval qs[r].length ≤ px.eval (maxFin fun r' : Fin (indexOnes.apply false (gen.generate w)).length =>
          (nthFrameWord (gen.generate w) r'.val).length) := nat_polynomial_eval_monotone px huLen
      have hpyLe : py.eval qs[r].length ≤ py.eval (maxFin fun r' : Fin (indexOnes.apply false (gen.generate w)).length =>
          (nthFrameWord (gen.generate w) r'.val).length) := nat_polynomial_eval_monotone py huLen
      have hBeq : px.eval (maxFin fun r' : Fin (indexOnes.apply false (gen.generate w)).length =>
          (nthFrameWord (gen.generate w) r'.val).length) + 2 = B :=
        congrArg (fun m => px.eval m + 2) hMeq.symm
      have heval (p : History ti) (y : Transcript F.witnessBits) :
          (F.verify ti).eval (Fin.append p y) =
            (p ci || (φ qs[r]).eval (Fin.append
              (fun a : Fin (px.eval qs[r].length) => p ⟨r * B + 1 + a.val, by have := a.isLt; dsimp [ti]; rw [← hMeq] at hpxLe; omega⟩)
              (fun b : Fin (py.eval qs[r].length) => y ⟨b.val, by have := b.isLt; dsimp [F, packedBatchRaw]; omega⟩))) := by
        have hcond' : ti.val / (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
            (nthFrameWord (gen.generate w) r.val).length) + 2) <
            (indexOnes.apply false (gen.generate w)).length ∧
            ti.val % (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
            (nthFrameWord (gen.generate w) r.val).length) + 2) =
            px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
            (nthFrameWord (gen.generate w) r.val).length) + 1 := by
          simpa [hBeq, hMeq] using And.intro hkk hmod
        dsimp only [F, packedBatchRaw]
        split
        · simp only [BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_either,
            UnboundedFormula.eval_input, UnboundedFormula.rename_inputs_eval]
          congr 1
          · have hci : (ti.val / (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
                (nthFrameWord (gen.generate w) r.val).length) + 2)) *
                (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
                (nthFrameWord (gen.generate w) r.val).length) + 2) = r * B := by
              rw [hBeq, hdiv]
            have hidxEq : (⟨(ti.val / (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
                (nthFrameWord (gen.generate w) r.val).length) + 2)) *
                (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
                (nthFrameWord (gen.generate w) r.val).length) + 2),
                  by have := ci.isLt; dsimp [ci] at this; omega⟩ : Fin (ti.val + F.witnessBits)) =
                Fin.castAdd F.witnessBits ci :=
              Fin.ext (by dsimp [ci]; exact hci)
            exact (congrArg (Fin.append p y) hidxEq).trans (Fin.append_left p y ci)
          · have hrr : ti.val / (px.eval (maxFin fun r : Fin (indexOnes.apply false (gen.generate w)).length =>
                (nthFrameWord (gen.generate w) r.val).length) + 2) = r := by rw [hBeq, hdiv]
            have hpxM : px.eval qs[r].length ≤ px.eval (M (frame w (encodeSigns (minSigns F.system)))) := hMeq.symm ▸ hpxLe
            have aux : ∀ (u' : List Bool) (hu' : u' = qs[r])
                (f : Fin (px.eval u'.length + py.eval u'.length) → Fin (ti.val + F.witnessBits)),
                (∀ a, (f a).val = if a.val < px.eval u'.length then r * B + 1 + a.val else ti.val + (a.val - px.eval u'.length)) →
                (φ u').eval (fun a => Fin.append p y (f a)) =
                  (φ qs[r]).eval (Fin.append
                    (fun a : Fin (px.eval qs[r].length) => p ⟨r * B + 1 + a.val, by have := a.isLt; dsimp [ti]; omega⟩)
                    (fun b : Fin (py.eval qs[r].length) => y ⟨b.val, by have := b.isLt; dsimp [F, packedBatchRaw]; omega⟩)) := by
              intro u' hu' f hf; subst hu'
              apply congrArg (φ qs[r]).eval; funext a
              by_cases ha : a.val < px.eval qs[r].length
              · have h1 : f a = Fin.castAdd F.witnessBits ⟨r * B + 1 + a.val, by dsimp [ti]; omega⟩ :=
                  Fin.ext (by rw [hf a, ite_eq_left ha]; rfl)
                have h2 : a = Fin.castAdd (py.eval qs[r].length) ⟨a.val, ha⟩ := Fin.ext rfl
                rw [h1, Fin.append_left]
                let lhsF : Fin (px.eval qs[r].length) → Bool := fun a => p ⟨r * B + 1 + a.val, by have := a.isLt; dsimp [ti]; omega⟩
                let rhsF : Fin (py.eval qs[r].length) → Bool := fun b => y ⟨b.val, by have := b.isLt; dsimp [F, packedBatchRaw]; omega⟩
                exact (Fin.append_left lhsF rhsF ⟨a.val, ha⟩).symm.trans (congrArg (Fin.append lhsF rhsF) h2.symm)
              · have hsub : a.val - px.eval qs[r].length < py.eval qs[r].length := by have := a.isLt; omega
                have h1 : f a = Fin.natAdd ti.val ⟨a.val - px.eval qs[r].length, by dsimp [F, packedBatchRaw]; omega⟩ :=
                  Fin.ext (by rw [hf a, ite_eq_right ha]; rfl)
                have h2 : a = Fin.natAdd (px.eval qs[r].length) ⟨a.val - px.eval qs[r].length, hsub⟩ :=
                  Fin.ext (by simp only [Fin.val_natAdd]; omega)
                rw [h1, Fin.append_right]
                let lhsF : Fin (px.eval qs[r].length) → Bool := fun a => p ⟨r * B + 1 + a.val, by have := a.isLt; dsimp [ti]; omega⟩
                let rhsF : Fin (py.eval qs[r].length) → Bool := fun b => y ⟨b.val, by have := b.isLt; dsimp [F, packedBatchRaw]; omega⟩
                exact (Fin.append_right lhsF rhsF ⟨a.val - px.eval qs[r].length, hsub⟩).symm.trans (congrArg (Fin.append lhsF rhsF) h2.symm)
            exact aux _ (by rw [hrr, hru]) _ (fun a => by split_ifs <;> simp only [hBeq, hdiv])
        · rename_i hnc; exact (hnc hcond').elim
      simp_rw [heval]
      constructor
      · rintro ⟨p, h0, _⟩
        refine ⟨fun a => p ⟨r * B + 1 + a.val, by dsimp [ti]; omega⟩, fun y => ?_⟩
        by_contra ht
        apply h0
        refine ⟨fun b => if hb : b.val < py.eval qs[r].length then y ⟨b.val, hb⟩ else false, ?_⟩
        simp only [updateHistory_self, Bool.false_or]
        convert Bool.eq_true_of_not_eq_false ht using 2
        funext a
        by_cases ha : a.val < px.eval qs[r].length
        · simp [Fin.append, Fin.addCases, ha, updateHistory, Fin.ext_iff, ci]; omega
        · simp [Fin.append, Fin.addCases, ha, show a.val - px.eval qs[r].length < py.eval qs[r].length by omega]; rfl
      · rintro ⟨x, hx⟩
        let p : History ti := fun s =>
          if hs : r * B + 1 ≤ s.val ∧ s.val - (r * B + 1) < px.eval qs[r].length then
            x ⟨s.val - (r * B + 1), hs.2⟩
          else false
        refine ⟨p, ?_, fun _ => false, by simp [updateHistory_self]⟩
        rintro ⟨y, hy⟩
        simp only [updateHistory_self, Bool.false_or] at hy
        have hxy := hx (fun b => y ⟨b.val, by simp [F, packedBatchRaw]; omega⟩)
        have heq : (φ qs[r]).eval (Fin.append
            (fun a : Fin (px.eval qs[r].length) => updateHistory p ci false ⟨r * B + 1 + a.val, by dsimp [ti]; omega⟩)
            (fun b : Fin (py.eval qs[r].length) => y ⟨b.val, by simp [F, packedBatchRaw]; omega⟩)) =
            (φ qs[r]).eval (Fin.append x (fun b : Fin (py.eval qs[r].length) => y ⟨b.val, by simp [F, packedBatchRaw]; omega⟩)) := by
          apply congrArg (φ qs[r]).eval
          congr 1; funext a
          have hne : (⟨r * B + 1 + a.val, by dsimp [ti]; omega⟩ : Fin ti.val) ≠ ci := by
            intro e; have := congrArg Fin.val e; dsimp [ci] at this; omega
          rw [updateHistory_ne p hne]
          simp [p, a.isLt]; omega
        rw [heq, hxy] at hy; cases hy
  rw [hframe.1, hfw]
  exact congrArg post.generate (congrArg (frame w) hrepEq.symm)

theorem extractMinGraph_FPParallelSigmaTwo_complete :
    InFPParallelSigmaTwo minGraphBits ∧
      ∀ f : List Bool → List Bool, InFPParallelSigmaTwo f → MetricReduces f minGraphBits :=
  ⟨extractMinGraph_in_FPParallelSigmaTwo, fun _ hf => extractMinGraph_FPParallelSigmaTwo_hard hf⟩

end NPOracle.SemanticGraph
