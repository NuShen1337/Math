import Theoretical.Quantum.QuantumIntervalsModel
import Theoretical.Quantum.Measurement
import Paper.RandomizedQuery

open scoped BigOperators

namespace NPOracle

namespace QuantumQuery

private def interior (lo len cut : Nat) : Prop := lo < cut ∧ cut < lo + len

private theorem interior_unique {lo len cut : Nat} {b : Nat} {i j : Fin b}
    (hi : interior (lo + i.val * len) len cut)
    (hj : interior (lo + j.val * len) len cut) : i = j := by
  have before {s t : Fin b} (h : s < t) : lo + s.val * len + len ≤ lo + t.val * len := by
    have hmul := Nat.mul_le_mul_right len (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hmul
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (Nat.not_lt_of_ge ((before h).trans (Nat.le_of_lt hj.1)) hi.2)
  · exact h
  · exact False.elim (Nat.not_lt_of_ge ((before h).trans (Nat.le_of_lt hi.1)) hj.2)

private theorem differs_in_interior {a lo len : Nat} (i j : Fin (a + 1)) (cut : Fin (a + 2))
    (hi : lo ≤ i.val ∧ i.val < lo + len) (hj : lo ≤ j.val ∧ j.val < lo + len)
    (hd : thresholdAnswer i cut ≠ thresholdAnswer j cut) : interior lo len cut.val := by
  unfold interior thresholdAnswer at *
  by_contra! hn
  by_cases hb : cut.val ≤ lo
  · have hci : cut.val ≤ i.val := hb.trans hi.1
    have hcj : cut.val ≤ j.val := hb.trans hj.1
    exact hd (by simp [hci, hcj])
  · have hcl := hn (Nat.lt_of_not_ge hb)
    have hci : ¬ cut.val ≤ i.val := Nat.not_le_of_lt (hi.2.trans_le hcl)
    have hcj : ¬ cut.val ≤ j.val := Nat.not_le_of_lt (hj.2.trans_le hcl)
    exact hd (by simp [hci, hcj])

private theorem select_mass {k n : Nat} {Bits : Type} [Fintype Bits]
    (cut : Bits → Fin k → Nat) (w : Bits → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hweight : ∑ b, w b = 1) (lo len : Nat) (hn : 0 < n) :
    ∃ j : Fin n, (∑ b, w b * (@ite ℝ (∃ i, interior (lo + j.val * len) len (cut b i))
      (Classical.propDecidable _) 1 0)) ≤ (k : ℝ) / n := by
  classical
  let mark (j : Fin n) (b : Bits) (i : Fin k) : Prop :=
    interior (lo + j.val * len) len (cut b i)
  let hit (j : Fin n) (b : Bits) := ∃ i, mark j b i
  let mass (j : Fin n) : ℝ := ∑ b, w b * (if hit j b then 1 else 0)
  have hsum : ∑ j, mass j ≤ k := by
    calc
      _ = ∑ b, w b * (∑ j : Fin n, if hit j b then (1 : ℝ) else 0) := by
        simp only [mass, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ b, w b * k := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (hw b)
        calc
          _ ≤ ∑ j : Fin n, ∑ i : Fin k, if mark j b i then (1 : ℝ) else 0 := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hj : hit j b
            · obtain ⟨i, hi⟩ := hj
              have hsingle := Finset.single_le_sum (s := Finset.univ)
                (f := fun i => if mark j b i then (1 : ℝ) else 0)
                (fun i _ => by split <;> norm_num) (Finset.mem_univ i)
              simpa [show hit j b from ⟨i, hi⟩, hi] using hsingle
            · simp only [ite_eq_right hj]
              apply Finset.sum_nonneg
              intro i _
              split <;> norm_num
          _ = ∑ i : Fin k, ∑ j : Fin n, if mark j b i then (1 : ℝ) else 0 := Finset.sum_comm
          _ ≤ ∑ _i : Fin k, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have hc : (Finset.univ.filter fun j => mark j b i).card ≤ 1 := by
              apply Finset.card_le_one.mpr
              intro j hj l hl
              exact interior_unique (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hc
          _ = k := by simp
      _ = k := by rw [← Finset.sum_mul, hweight, one_mul]
  have hj : ∃ j : Fin n, mass j ≤ (k : ℝ) / n := by
    by_contra! h
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hs : (∑ _j : Fin n, (k : ℝ) / n) < ∑ j, mass j :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [mul_comm, div_mul_cancel₀ _ hn'.ne'] at hs
    exact (hs.not_ge hsum)
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  convert hj using 1
  exact Finset.sum_congr rfl fun b _ => by
    by_cases h : hit j b <;> simp [mass, hit, mark, h] at *

private theorem select_interval {a n : Nat} {Ω B : Type} [Fintype Ω] [Fintype B]
    {width : Nat → Nat} (P : Ω → Plan (Fin (a + 2)) B width) (t : Nat)
    (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (x : Ω → EuclideanSpace ℂ B) (hx : ∀ z, ‖x z‖ = 1)
    (lo len : Nat) (hn : 0 < n) :
    ∃ j : Fin n, ∀ u v : Fin (a + 1),
      lo + j.val * len ≤ u.val ∧ u.val < lo + j.val * len + len →
      lo + j.val * len ≤ v.val ∧ v.val < lo + j.val * len + len →
      (∑ z, prior z * dist ((P z).step t (thresholdAnswer u) (x z))
        ((P z).step t (thresholdAnswer v) (x z))) ≤ 2 * Real.sqrt ((width t : ℝ) / n) := by
  classical
  let addr (z : Ω) (b : B) (i : Fin (width t)) :=
    let batch := (P z).batch t
    batch.key ((batch.layout b).1 i)
  let w (p : Ω × B) := prior p.1 * ‖x p.1 p.2‖ ^ 2
  have hw : ∑ p, w p = 1 := by
    simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hx,
      one_pow, mul_one, hprior]
  obtain ⟨j, hj⟩ := select_mass (fun p i => (addr p.1 p.2 i).val) w
    (fun p => mul_nonneg (hp p.1) (sq_nonneg _)) hw lo len hn
  refine ⟨j, ?_⟩
  intro u v hu hv
  let hit (z : Ω) (b : B) := ∃ i, interior (lo + j.val * len) len (addr z b i).val
  let mass (z : Ω) : ℝ := ∑ b, ‖x z b‖ ^ 2 * (@ite ℝ (hit z b) (Classical.propDecidable _) 1 0)
  have hmass (z : Ω) : 0 ≤ mass z := by
    apply Finset.sum_nonneg
    intro b _
    split <;> positivity
  have hdist (z : Ω) :
      dist ((P z).step t (thresholdAnswer u) (x z))
        ((P z).step t (thresholdAnswer v) (x z)) ≤ 2 * Real.sqrt (mass z) := by
    let batch := (P z).batch t
    let _ : Fintype (BatchBasis batch.Label batch.Work (width t)) := Fintype.ofEquiv B batch.layout
    simp only [Plan.step, ((P z).post_isometry t).dist_eq]
    rw [(basisRelabel_isometry batch.layout.symm).dist_eq]
    have hd := batch_dist_le_mask (thresholdAnswer u ∘ batch.key)
      (thresholdAnswer v ∘ batch.key) (basisRelabel batch.layout (x z))
    rw [basisMask_norm] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    rw [← Equiv.sum_comp batch.layout]
    apply Finset.sum_le_sum
    intro b _
    simp only [basisRelabel_apply, Equiv.symm_apply_apply]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases hb : batchMismatch (thresholdAnswer u ∘ batch.key)
        (thresholdAnswer v ∘ batch.key) (batch.layout b)
    · obtain ⟨i, hi⟩ := hb
      have hh : hit z b := ⟨i, differs_in_interior u v _ hu hv hi⟩
      rw [ite_eq_left (show batchMismatch (thresholdAnswer u ∘ batch.key)
        (thresholdAnswer v ∘ batch.key) (batch.layout b) from ⟨i, hi⟩), ite_eq_left hh]
    · simp only [ite_eq_right hb]
      split <;> norm_num
  have hj' : (∑ z, prior z * mass z) ≤ (width t : ℝ) / n := by
    simpa only [w, hit, mass, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc] using hj
  calc
    _ ≤ ∑ z, prior z * (2 * Real.sqrt (mass z)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hdist z) (hp z)
    _ = 2 * ∑ z, prior z * Real.sqrt (mass z) := by
      simp only [Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mean_sqrt_le_sqrt_mean prior mass hp hprior hmass).trans (Real.sqrt_le_sqrt hj')) (by norm_num)

theorem step_norm {Q B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan Q B width) (t : Nat) (answer : Q → Bool) (x : EuclideanSpace ℂ B) :
    ‖P.step t answer x‖ = ‖x‖ := by
  let _ : Fintype (BatchBasis (P.batch t).Label (P.batch t).Work (width t)) :=
    Fintype.ofEquiv B (P.batch t).layout
  have hpost (y : EuclideanSpace ℂ B) : ‖P.post t y‖ = ‖y‖ := by
    simpa only [P.post_zero, dist_zero_right] using (P.post_isometry t).dist_eq y 0
  simp only [Plan.step, hpost, basisRelabel_norm]

private theorem step_isometry {Q B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan Q B width) (t : Nat) (answer : Q → Bool) :
    Isometry (P.step t answer) := by
  let _ : Fintype (BatchBasis (P.batch t).Label (P.batch t).Work (width t)) :=
    Fintype.ofEquiv B (P.batch t).layout
  exact (P.post_isometry t).comp ((basisRelabel_isometry (P.batch t).layout.symm).comp
    ((basisRelabel_isometry (batchPermutation (answer ∘ (P.batch t).key))).comp
      (basisRelabel_isometry (P.batch t).layout)))

theorem state_norm {Q B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan Q B width) (t : Nat) (answer : Q → Bool) :
    ‖P.state t answer‖ = 1 := by
  induction t with
  | zero => exact P.initial_unit
  | succ t ih => simpa only [Plan.state, runPrefix, step_norm] using ih

private theorem keep_interval {a r : Nat} {Ω B : Type} [Fintype Ω] [Fintype B] {width : Nat → Nat}
    (P : Ω → Plan (Fin (a + 2)) B width) (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1) (parts : Nat → Nat) (err : ℝ)
    (hpart : ∀ t < r, 0 < parts t)
    (herror : ∀ t < r, 2 * Real.sqrt ((width t : ℝ) / parts t) ≤ err)
    (hsize : 2 * (∏ t ∈ Finset.range r, parts t) ≤ a + 1) :
    ∃ lo : Nat, ∃ ref : Ω → EuclideanSpace ℂ B,
      (∀ z, ‖ref z‖ = 1) ∧ lo + (a + 1) / (∏ t ∈ Finset.range r, parts t) ≤ a + 1 ∧
      ∀ i : Fin (a + 1), lo ≤ i.val →
        i.val < lo + (a + 1) / (∏ t ∈ Finset.range r, parts t) →
        (∑ z, prior z * dist ((P z).state r (thresholdAnswer i)) (ref z)) ≤ (r : ℝ) * err := by
  induction r with
  | zero =>
    refine ⟨0, fun z => (P z).initial, fun z => (P z).initial_unit, by simp, ?_⟩
    intro i _ _
    simp [Plan.state, runPrefix]
  | succ t ih =>
    let p := ∏ j ∈ Finset.range t, parts j
    let len := (a + 1) / (p * parts t)
    have ht : 0 < parts t := hpart t (Nat.lt_succ_self _)
    have hprod : ∏ j ∈ Finset.range (t + 1), parts j = p * parts t :=
      Finset.prod_range_succ parts t
    rw [hprod] at hsize ⊢
    have hp0 : 0 < p := Finset.prod_pos fun j hj => hpart j (by
      have := Finset.mem_range.mp hj
      omega)
    have hprev : 2 * p ≤ a + 1 :=
      (Nat.le_mul_of_pos_right (2 * p) ht).trans (by simpa [Nat.mul_assoc] using hsize)
    obtain ⟨lo, ref, href, hlo, hclose⟩ := ih (fun j hj => hpart j (by omega))
      (fun j hj => herror j (by omega)) hprev
    change lo + (a + 1) / p ≤ a + 1 at hlo
    obtain ⟨j, hj⟩ := select_interval P t prior hp hprior ref href lo len ht
    let start := lo + j.val * len
    have hjend : start + len ≤ lo + (a + 1) / p := by
      have hmul := Nat.mul_le_mul_right len (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hmul
      have hdiv : parts t * len ≤ (a + 1) / p := by
        dsimp only [len]
        rw [← Nat.div_div_eq_div_mul, Nat.mul_comm]
        exact Nat.div_mul_le_self _ _
      dsimp only [start]
      omega
    have hl : 0 < len := by
      apply Nat.div_pos _ (Nat.mul_pos hp0 ht)
      omega
    let anchor : Fin (a + 1) := ⟨start, by have hh := hjend.trans hlo; omega⟩
    refine ⟨start, fun z => (P z).step t (thresholdAnswer anchor) (ref z),
      fun z => (step_norm (P z) _ _ _).trans (href z), hjend.trans hlo, ?_⟩
    intro i hi₁ hi₂
    have hi₀ : lo ≤ i.val := (Nat.le_add_right lo _).trans hi₁
    have hi₃ : i.val < lo + (a + 1) / p := hi₂.trans_le hjend
    have hlocal := hj i anchor ⟨hi₁, hi₂⟩ ⟨Nat.le_refl _, by change start < start + len; omega⟩
    calc
      _ ≤ ∑ z, prior z * (dist ((P z).state t (thresholdAnswer i)) (ref z) +
          dist ((P z).step t (thresholdAnswer i) (ref z))
            ((P z).step t (thresholdAnswer anchor) (ref z))) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (hp z)
        change dist ((P z).step t (thresholdAnswer i) ((P z).state t (thresholdAnswer i))) _ ≤ _
        simpa only [(step_isometry (P z) t (thresholdAnswer i)).dist_eq] using
          dist_triangle ((P z).step t (thresholdAnswer i) ((P z).state t (thresholdAnswer i)))
            ((P z).step t (thresholdAnswer i) (ref z))
            ((P z).step t (thresholdAnswer anchor) (ref z))
      _ ≤ (t : ℝ) * err + err := by
        simp only [mul_add, Finset.sum_add_distrib]
        exact add_le_add (hclose i hi₀ hi₃) (hlocal.trans (herror t (Nat.lt_succ_self _)))
      _ = _ := by push_cast; ring

/-- An input-independent mixture may use different layouts and operations at
each sampled plan. The same interval is retained for all plans. -/
theorem mixture_interval_hybrid_bound {a r : Nat} {width parts : Nat → Nat} {γ : ℝ}
    {Ω B : Type} [Fintype Ω] [Fintype B]
    (P : Ω → Plan (Fin (a + 2)) B width) (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (hγ : 0 < γ) (hr : 0 < r)
    (hpart : ∀ t < r, 0 < parts t)
    (herror : ∀ t < r, 2 * Real.sqrt ((width t : ℝ) / parts t) ≤ γ / (2 * r))
    (success : ∀ i, 1 / 2 + γ ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, parts t) := by
  by_contra! hsize
  obtain ⟨lo, ref, _, hlo, hclose⟩ := keep_interval P prior hp hprior parts (γ / (2 * r))
    hpart herror hsize
  let count := ∏ t ∈ Finset.range r, parts t
  have hcount : 0 < count := Finset.prod_pos (fun j hj => hpart j (Finset.mem_range.mp hj))
  have hlen : 2 ≤ (a + 1) / count := (Nat.le_div_iff_mul_le hcount).2 hsize
  change lo + (a + 1) / count ≤ a + 1 at hlo
  let i : Fin a := ⟨lo, by omega⟩
  let u (z : Ω) := (P z).state r (thresholdAnswer i.castSucc)
  let v (z : Ω) := (P z).state r (thresholdAnswer i.succ)
  have hu : (∑ z, prior z * dist (u z) (ref z)) ≤ (r : ℝ) * (γ / (2 * r)) :=
    hclose i.castSucc (Nat.le_refl _) (by change lo < lo + (a + 1) / count; omega)
  have hv : (∑ z, prior z * dist (v z) (ref z)) ≤ (r : ℝ) * (γ / (2 * r)) :=
    hclose i.succ (Nat.le_succ _) (by change lo + 1 < lo + (a + 1) / count; omega)
  have hreal : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hbound : (∑ z, prior z * dist (u z) (v z)) ≤ γ := by
    calc
      _ ≤ ∑ z, prior z * (dist (u z) (ref z) + dist (v z) (ref z)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (by simpa only [dist_comm (ref z) (v z)] using dist_triangle (u z) (ref z) (v z)) (hp z)
      _ ≤ (r : ℝ) * (γ / (2 * r)) + (r : ℝ) * (γ / (2 * r)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        exact add_le_add hu hv
      _ = γ := by field_simp; ring
  let event (z : Ω) : B → Prop := fun b => (P z).output b = parityLabel i.castSucc
  have hs (z : Ω) : (fun b => (P z).output b = parityLabel i.succ) = (fun b => ¬ event z b) := by
    funext b
    apply propext
    have hflip := parity_label_flips i
    dsimp only [event]
    generalize parityLabel i.castSucc = s at hflip ⊢
    generalize parityLabel i.succ = t at hflip ⊢
    cases s <;> cases t <;> cases (P z).output b <;> simp_all
  have hvcompl : (∑ z, prior z * eventProbability (fun b => ¬ event z b) (v z)) +
      (∑ z, prior z * eventProbability (event z) (v z)) = 1 := by
    have hpoint (z : Ω) :
        eventProbability (fun b => ¬ event z b) (v z) + eventProbability (event z) (v z) = 1 := by
      rw [add_comm, eventProbability_compl_add _ _ (state_norm (P z) _ _)]
    simp only [← Finset.sum_add_distrib, ← mul_add, hpoint, mul_one, hprior]
  have ht₁ : 1 / 2 + γ ≤ ∑ z, prior z * eventProbability (event z) (u z) := success i.castSucc
  have ht₂ : 1 / 2 + γ ≤ ∑ z, prior z * eventProbability (fun b => ¬ event z b) (v z) := by
    simpa only [← hs] using success i.succ
  have hgap : (∑ z, prior z * eventProbability (event z) (u z)) -
      (∑ z, prior z * eventProbability (event z) (v z)) ≤ γ := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left ?_ (hp z))).trans hbound
    exact (le_abs_self _).trans
      (eventProbability_dist (event z) (u z) (v z) (state_norm (P z) _ _) (state_norm (P z) _ _))
  linarith only [hvcompl, ht₁, ht₂, hgap, hγ]

theorem interval_hybrid_bound {a r : Nat} {width parts : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (hpart : ∀ t < r, 0 < parts t)
    (herror : ∀ t < r, 2 * Real.sqrt ((width t : ℝ) / parts t) ≤ γ / (2 * r))
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ)) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, parts t) := by
  obtain ⟨B, finite, P, success⟩ := h
  exact mixture_interval_hybrid_bound (fun _ : Unit => P) (fun _ => 1)
    (fun _ => zero_le_one) (by simp) hγ hr hpart herror (by simpa using success)

private theorem intervalParts_pos (r k : Nat) (γ : ℝ) : 0 < intervalParts r k γ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem intervalParts_error {r : Nat} (k : Nat) {γ : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    2 * Real.sqrt ((k : ℝ) / intervalParts r k γ) ≤ γ / (2 * r) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hb : 0 < (intervalParts r k γ : ℝ) := Nat.cast_pos.mpr (intervalParts_pos r k γ)
  have hc : 16 * (r : ℝ) ^ 2 * k / γ ^ 2 ≤ (intervalParts r k γ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hc := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hc
  have hd : (k : ℝ) / intervalParts r k γ ≤ γ ^ 2 / (16 * (r : ℝ) ^ 2) :=
    (div_le_div_iff₀ hb (by positivity)).2 (by simpa only [mul_comm, mul_left_comm] using hc)
  calc
    _ ≤ 2 * Real.sqrt (γ ^ 2 / (16 * (r : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by norm_num)
    _ = _ := by
      rw [show γ ^ 2 / (16 * (r : ℝ) ^ 2) = (γ / (4 * r)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      ring

/-- UQ6 for finite mixtures of bit-query plans with a common fixed schedule. -/
theorem fixed_round_mixture_lower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    {Ω B : Type} [Fintype Ω] [Fintype B]
    (P : Ω → Plan (Fin (a + 2)) B width) (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (hγ : 0 < γ) (hr : 0 < r)
    (success : ∀ i, 1 / 2 + γ ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, intervalParts r (width t) γ) :=
  mixture_interval_hybrid_bound P prior hp hprior hγ hr
    (fun t _ => intervalParts_pos r (width t) γ) (fun t _ => intervalParts_error (width t) hγ hr) success

/-- UQ6 for the finite fixed-schedule bit-query model of UQ1. -/
theorem fixed_round_interval_lower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ)) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, intervalParts r (width t) γ) :=
  interval_hybrid_bound hγ hr (fun t _ => intervalParts_pos r (width t) γ)
    (fun t _ => intervalParts_error (width t) hγ hr) h

end QuantumQuery

end NPOracle
