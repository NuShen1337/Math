import Theoretical.Quantum.OrderedCutTreeModel
import Theoretical.Quantum.HilbertBound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace NPOracle

namespace HilbertBound

private theorem cross_reindex (K : Nat → Nat → ℝ) (x : Nat → ℝ) (lo m n : Nat)
    (hentry : ∀ i j, i < j → 0 ≤ K i j ∧ K i j ≤ 1 / ((j - i : Nat) : ℝ)) :
    2 * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      K (lo + i) (lo + m + j) * x (lo + i) * x (lo + m + j)) ≤
      (Real.pi + 1) * ((∑ i ∈ Finset.range m, x (lo + i) ^ 2) +
        ∑ j ∈ Finset.range n, x (lo + m + j) ^ 2) := by
  let L (i : Nat) := lo + (m - 1 - i)
  let R (j : Nat) := lo + m + j
  have hb (i : Nat) (hi : i < m) (j : Nat) (_hj : j < n) :
      0 ≤ K (L i) (R j) ∧ K (L i) (R j) ≤ entry i j := by
    have hlt : L i < R j := by dsimp only [L, R]; omega
    have he : R j - L i = i + j + 1 := by dsimp only [L, R]; omega
    have h := hentry _ _ hlt
    rw [he] at h
    simpa only [Nat.cast_add, Nat.cast_one, entry] using h
  have hc := cross_cut_quadratic m n (fun i j => K (L i) (R j)) hb (x ∘ L) (x ∘ R)
  have hsum (f : Nat → ℝ) :
      (∑ i ∈ Finset.range m, f (m - 1 - i)) = ∑ i ∈ Finset.range m, f i := by
    simpa only [Nat.sub_sub] using (Finset.sum_range_reflect f m)
  have h₁ : (∑ i ∈ Finset.range m, (x (L i)) ^ 2) = ∑ i ∈ Finset.range m, (x (lo + i)) ^ 2 :=
    hsum fun i => x (lo + i) ^ 2
  have h₂ : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      K (L i) (R j) * x (L i) * x (R j)) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        K (lo + i) (R j) * x (lo + i) * x (R j) :=
    hsum fun i => ∑ j ∈ Finset.range n, K (lo + i) (R j) * x (lo + i) * x (R j)
  simpa only [Function.comp_apply, h₁, h₂, R] using hc

/-- The sum of cross-cut quadratic forms along a split tree is bounded by
its depth times the Hilbert bound. At each depth the underlying intervals are
disjoint. -/
theorem cut_tree_quadratic (T : CutTree) (K : Nat → Nat → ℝ) (x : Nat → ℝ) (lo : Nat)
    (hK : ∀ i j, K i j = K j i)
    (hentry : ∀ i j, i < j → 0 ≤ K i j ∧ K i j ≤ 1 / ((j - i : Nat) : ℝ))
    (hz : T.zeroInLeaves K lo) :
    (∑ i ∈ Finset.range T.length, ∑ j ∈ Finset.range T.length,
        K (lo + i) (lo + j) * x (lo + i) * x (lo + j)) ≤
      (Real.pi + 1) * T.depth * ∑ i ∈ Finset.range T.length, x (lo + i) ^ 2 := by
  induction T generalizing lo with
  | leaf n =>
    change ∀ i < n, ∀ j < n, K (lo + i) (lo + j) = 0 at hz
    simp only [CutTree.length, CutTree.depth, Nat.cast_zero, mul_zero, zero_mul]
    apply Finset.sum_nonpos
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    rw [hz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj), zero_mul, zero_mul]
  | fork l r hl hr =>
    let m := l.length
    let n := r.length
    let a (i : Nat) := lo + i
    let b (j : Nat) := lo + m + j
    let form (i j : Nat) := K i j * x i * x j
    let LL := ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, form (a i) (a j)
    let RR := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, form (b i) (b j)
    let LR := ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, form (a i) (b j)
    let RL := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, form (b i) (a j)
    let xL := ∑ i ∈ Finset.range m, x (a i) ^ 2
    let xR := ∑ j ∈ Finset.range n, x (b j) ^ 2
    let C := Real.pi + 1
    let dep := max l.depth r.depth
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hsym (i j : Nat) : form i j = form j i := by
      dsimp only [form]
      rw [hK i j]
      ring
    have hLR : RL = LR := by
      dsimp only [RL, LR]
      rw [Finset.sum_comm]
      simp only [hsym (b _) (a _)]
    have hquad : (∑ i ∈ Finset.range (m + n), ∑ j ∈ Finset.range (m + n),
        form (a i) (a j)) = LL + RR + 2 * LR := by
      have hshift (i : Nat) : a (m + i) = b i := by dsimp only [a, b]; omega
      rw [Finset.sum_range_add]
      simp only [Finset.sum_range_add, hshift, Finset.sum_add_distrib]
      change LL + LR + (RL + RR) = _
      rw [hLR]
      ring
    have hmass : (∑ i ∈ Finset.range (m + n), x (lo + i) ^ 2) = xL + xR := by
      rw [Finset.sum_range_add]
      simp only [Nat.add_assoc, xL, xR, a, b]
    have hzl : l.zeroInLeaves K lo := hz.1
    have hzr : r.zeroInLeaves K (lo + l.length) := hz.2
    have hLL : LL ≤ C * (dep : ℝ) * xL := by
      have hstep : C * (l.depth : ℝ) ≤ C * dep :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) hC
      exact (hl lo hzl).trans (mul_le_mul_of_nonneg_right hstep (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hRR : RR ≤ C * (dep : ℝ) * xR := by
      have hstep : C * (r.depth : ℝ) ≤ C * dep :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) hC
      exact (hr (lo + m) hzr).trans (mul_le_mul_of_nonneg_right hstep (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcross : 2 * LR ≤ C * (xL + xR) := cross_reindex K x lo m n hentry
    change (∑ i ∈ Finset.range (m + n), ∑ j ∈ Finset.range (m + n),
        form (a i) (a j)) ≤ C * ((dep + 1 : Nat) : ℝ) * ∑ i ∈ Finset.range (m + n), x (lo + i) ^ 2
    rw [hquad, hmass, Nat.cast_succ]
    nlinarith only [hLL, hRR, hcross]

private def within (S : Finset Nat) (lo n : Nat) : Finset Nat := S.filter fun p => lo < p ∧ p < lo + n

private theorem balanced_tree_of_cuts (S : Finset Nat) (lo n L : Nat)
    (hcount : (within S lo n).card < 2 ^ L) (K : Nat → Nat → ℝ)
    (hzero : ∀ i j, (¬ ∃ p ∈ S, min i j < p ∧ p ≤ max i j) → K i j = 0) :
    ∃ T : CutTree, T.length = n ∧ T.depth ≤ L ∧ T.zeroInLeaves K lo := by
  classical
  induction L generalizing lo n with
  | zero =>
    have hz : within S lo n = ∅ := Finset.card_eq_zero.mp (by simpa using (Nat.lt_one_iff.mp hcount))
    refine ⟨.leaf n, rfl, le_rfl, ?_⟩
    intro i hi j hj
    apply hzero
    rintro ⟨p, hp, hmin, hmax⟩
    have hmem : p ∈ within S lo n := by
      have hmin₀ : lo ≤ min (lo + i) (lo + j) := le_min (by omega) (by omega)
      have hmax₀ : max (lo + i) (lo + j) < lo + n := max_lt (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨hp, hmin₀.trans_lt hmin, hmax.trans_lt hmax₀⟩
    simp [hz] at hmem
  | succ L ih =>
    let points := within S lo n
    by_cases hempty : points.card = 0
    · obtain ⟨T, hlen, hd, hz⟩ := ih lo n (by
        change points.card < 2 ^ L
        rw [hempty]
        exact Nat.two_pow_pos _)
      exact ⟨T, hlen, hd.trans (Nat.le_succ _), hz⟩
    · let d := points.card
      let mid : Fin d := ⟨d / 2, Nat.div_lt_self (Nat.pos_of_ne_zero hempty) (by decide)⟩
      let order := points.orderIsoOfFin (k := d) rfl
      let cut := (order mid).val
      have hmem : cut ∈ points := (order mid).property
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hmem
      let left := cut - lo
      let right := n - left
      have hjoin : left + right = n := by dsimp only [left, right]; omega
      have hcut : lo + left = cut := by dsimp only [left]; omega
      have hright : lo + left + right = lo + n := by omega
      have hleftSub : within S lo left ⊆ points := by
        intro p hp
        obtain ⟨hs, h₁, h₂⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hs, h₁, h₂.trans (hcut ▸ hhi : lo + left < lo + n)⟩
      have hrightSub : within S (lo + left) right ⊆ points := by
        intro p hp
        obtain ⟨hs, h₁, h₂⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hs, by omega, by omega⟩
      have hl : (within S lo left).card ≤ mid.val := by
        let pack (p : within S lo left) : points := ⟨p.val, hleftSub p.property⟩
        let f (p : within S lo left) : Fin mid.val :=
          ⟨(order.symm (pack p)).val, by
            have hp : p.val < cut := ((Finset.mem_filter.mp p.property).2.2).trans_le hcut.le
            have hlt : pack p < order mid := hp
            have hc : order.symm (pack p) < mid := by
              simpa only [OrderIso.symm_apply_apply] using order.symm.strictMono hlt
            exact hc⟩
        have hf : Function.Injective f := by
          intro p q he
          apply Subtype.ext
          have he' : order.symm (pack p) = order.symm (pack q) :=
            Fin.ext (congrArg (fun x : Fin mid.val => x.val) he)
          exact congrArg (fun x : points => x.val) (order.symm.injective he')
        simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
      have hr : (within S (lo + left) right).card ≤ d - mid.val - 1 := by
        let pack (p : within S (lo + left) right) : points := ⟨p.val, hrightSub p.property⟩
        have hat (p : within S (lo + left) right) : mid < order.symm (pack p) := by
          have hp : cut < p.val := hcut.symm.le.trans_lt (Finset.mem_filter.mp p.property).2.1
          have hlt : order mid < pack p := hp
          simpa only [OrderIso.symm_apply_apply] using order.symm.strictMono hlt
        let f (p : within S (lo + left) right) : Fin (d - mid.val - 1) :=
          ⟨(order.symm (pack p)).val - mid.val - 1, by
            have ht := hat p
            have hle := (order.symm (pack p)).isLt
            change mid.val < (order.symm (pack p)).val at ht
            omega⟩
        have hf : Function.Injective f := by
          intro p q he
          apply Subtype.ext
          have he' := congrArg (fun x : Fin (d - mid.val - 1) => x.val) he
          have hp := hat p
          have hq := hat q
          change mid.val < (order.symm (pack p)).val at hp
          change mid.val < (order.symm (pack q)).val at hq
          change (order.symm (pack p)).val - mid.val - 1 =
            (order.symm (pack q)).val - mid.val - 1 at he'
          have he'' : order.symm (pack p) = order.symm (pack q) := Fin.ext (by omega)
          exact congrArg (fun x : points => x.val) (order.symm.injective he'')
        simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
      have hd : d < 2 ^ L * 2 := by simpa only [pow_succ] using hcount
      have hm : mid.val = d / 2 := rfl
      obtain ⟨l, hll, hld, hlz⟩ := ih lo left (by omega)
      obtain ⟨r, hrl, hrd, hrz⟩ := ih (lo + left) right (by omega)
      refine ⟨.fork l r, ?_, ?_, ?_⟩
      · simpa only [CutTree.length, hll, hrl] using hjoin
      · exact Nat.succ_le_succ (max_le hld hrd)
      · exact ⟨hlz, by rw [hll]; exact hrz⟩

theorem logarithmic_cut_quadratic (S : Finset Nat) (K : Nat → Nat → ℝ) (x : Nat → ℝ) (N : Nat)
    (hK : ∀ i j, K i j = K j i)
    (hentry : ∀ i j, i < j → 0 ≤ K i j ∧ K i j ≤ 1 / ((j - i : Nat) : ℝ))
    (hzero : ∀ i j, (¬ ∃ p ∈ S, min i j < p ∧ p ≤ max i j) → K i j = 0) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, K i j * x i * x j) ≤
      (Real.pi + 1) * Nat.clog 2 (S.card + 1) * ∑ i ∈ Finset.range N, x i ^ 2 := by
  let L := Nat.clog 2 (S.card + 1)
  have hle : (within S 0 N).card ≤ S.card := Finset.card_filter_le _ _
  have hpow := Nat.le_pow_clog (b := 2) (x := S.card + 1) (by decide)
  obtain ⟨T, hlen, hdep, hz⟩ := balanced_tree_of_cuts S 0 N L
    (hle.trans_lt (Nat.lt_of_succ_le hpow)) K hzero
  have h := cut_tree_quadratic T K x 0 hK hentry hz
  rw [hlen] at h
  simp only [Nat.zero_add] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdep) (by positivity))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end HilbertBound

end NPOracle
