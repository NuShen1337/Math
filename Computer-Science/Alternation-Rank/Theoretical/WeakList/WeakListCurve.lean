import Theoretical.WeakList.WeakListAlgebra
import Theoretical.WeakList.WeakListCurveModel
import Theoretical.Witness.RandomCutSampling
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial

namespace NPOracle.WeakList

section CurveHom

theorem RingOps.Hom.quadCurve_eq {α β : Type} {R : RingOps α} {S : RingOps β} {f : α → β}
    (hf : RingOps.Hom R S f) {s : Nat} (x u v : Fin s → α) (t : α) (i : Fin s) :
    f (quadCurve R x u v t i) = quadCurve S (f ∘ x) (f ∘ u) (f ∘ v) (f t) i := by
  simp [quadCurve, hf.map_add, hf.map_mul]

theorem RingOps.Hom.pinnedCurve_eq {α β : Type} {R : RingOps α} {S : RingOps β} {f : α → β}
    (hf : RingOps.Hom R S f) {s : Nat} (x a v : Fin s → α) (t₀ t : α) (i : Fin s) :
    f (pinnedCurve R x a v t₀ t i) = pinnedCurve S (f ∘ x) (f ∘ a) (f ∘ v) (f t₀) (f t) i := by
  simp [pinnedCurve, quadCurve, hf.map_add, hf.map_sub, hf.map_mul, hf.map_inv]

theorem RingOps.Hom.pinnedCurveWithZero_eq {α β : Type} {R : RingOps α} {S : RingOps β} {f : α → β}
    (hf : RingOps.Hom R S f) {s : Nat} (x a v : Fin s → α) (t₀ t : α) (i : Fin s) :
    f (pinnedCurveWithZero R x a v t₀ t i) =
      pinnedCurveWithZero S (f ∘ x) (f ∘ a) (f ∘ v) (f t₀) (f t) i := by
  unfold pinnedCurveWithZero
  rw [hf.map_eq, hf.map_zero]
  split_ifs
  · rfl
  · exact hf.pinnedCurve_eq x a v t₀ t i

theorem curveSamples_map {α β : Type} (f : α → β) {J B : Nat}
    (pts : Fin J → α) (lists : Fin J → Fin B → Option α) :
    (fun idx => (curveSamples pts lists idx).map (fun pt => (f pt.1, f pt.2))) =
      curveSamples (f ∘ pts) (fun j b => (lists j b).map f) := by
  funext idx; unfold curveSamples
  by_cases hB : 0 < B
  · rw [dite_eq_left hB, dite_eq_left hB]; dsimp only
    cases lists ⟨idx.val / B, _⟩ ⟨idx.val % B, _⟩ <;> rfl
  · rw [dite_eq_right hB, dite_eq_right hB]; rfl

theorem RingOps.Hom.curveDecodeValues_eq {α β : Type} {R : RingOps α} {S : RingOps β} {f : α → β}
    (hf : RingOps.Hom R S f) {J B D W t : Nat} (h : Nat)
    (pts : Fin J → α) (lists : Fin J → Fin B → Option α) (rs : Fin t → α) (i : Fin (W / D)) :
    (curveDecodeValues R h pts lists rs i : Option α).map f =
      curveDecodeValues S h (f ∘ pts) (fun j b => (lists j b).map f) (f ∘ rs) i := by
  unfold curveDecodeValues
  have hs := congrFun (hf.sudanDecode_eq D W (J * B) t h rs (curveSamples pts lists)) i
  rw [show (fun k => f (rs k)) = f ∘ rs from rfl, curveSamples_map] at hs
  rw [← hs]
  cases sudanDecode R D W (J * B) t h rs (curveSamples pts lists) i <;> rfl

theorem RingOps.Hom.localDecoder_eq {α β : Type} {R : RingOps α} {S : RingOps β} {f : α → β}
    (hf : RingOps.Hom R S f) {J B D W t : Nat} (h : Nat)
    (pts : Fin J → α) (lists : Fin J → Fin B → Option α) (rs : Fin t → α) (t₀ z : α) :
    (localDecoder R (D := D) (W := W) h pts lists rs t₀ z).map f =
      localDecoder S (D := D) (W := W) h (f ∘ pts) (fun j b => (lists j b).map f) (f ∘ rs) (f t₀) (f z) := by
  unfold localDecoder
  rw [hf.map_eq, hf.map_zero]
  by_cases hz : S.eq (f t₀) S.zero = true
  · rw [ite_eq_left hz, ite_eq_left hz]; rfl
  · rw [ite_eq_right hz, ite_eq_right hz]; dsimp only
    rw [hf.filterUniqueRoot_eq, hf.sudanDecode_eq,
      show (fun k => f (rs k)) = f ∘ rs from rfl, curveSamples_map]

end CurveHom

section CurveAlgebra

variable {F : Type} [Field F] [DecidableEq F]

theorem quadCurve_ofField {s : Nat} (x u v : Fin s → F) (t : F) (i : Fin s) :
    quadCurve (RingOps.ofField F) x u v t i = x i + t * u i + t ^ 2 * v i := by
  simp [quadCurve, RingOps.ofField, sq, add_assoc]

theorem quadCurve_zero {s : Nat} (x u v : Fin s → F) :
    quadCurve (RingOps.ofField F) x u v 0 = x := by
  funext i; simp [quadCurve_ofField]

theorem pinnedCurve_formula {s : Nat} (x a v : Fin s → F) {t₀ : F} (ht₀ : t₀ ≠ 0) (t : F) (i : Fin s) :
    pinnedCurve (RingOps.ofField F) x a v t₀ t i =
      (1 - t / t₀) * x i + (t / t₀) * a i + t * (t - t₀) * v i := by
  simp only [pinnedCurve, quadCurve, RingOps.ofField]
  field_simp [ht₀]; ring

theorem pinnedCurve_eval_at_t₀ {s : Nat} (x a v : Fin s → F) {t₀ : F} (ht₀ : t₀ ≠ 0) :
    pinnedCurve (RingOps.ofField F) x a v t₀ t₀ = a := by
  funext i; rw [pinnedCurve_formula x a v ht₀ t₀ i, div_self ht₀]; ring

/-- Explicit bijection `(u, v) ↦ (C(t₁), C(t₂))` for distinct nonzero `t₁, t₂`. -/
def quadCurve_pair_equiv {s : Nat} (x : Fin s → F) {t₁ t₂ : F}
    (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) (h12 : t₁ ≠ t₂) :
    ((Fin s → F) × (Fin s → F)) ≃ ((Fin s → F) × (Fin s → F)) where
  toFun p := (quadCurve (RingOps.ofField F) x p.1 p.2 t₁,
              quadCurve (RingOps.ofField F) x p.1 p.2 t₂)
  invFun q :=
    let v : Fin s → F := fun i => ((q.2 i - x i) / t₂ - (q.1 i - x i) / t₁) / (t₂ - t₁)
    let u : Fin s → F := fun i => (q.1 i - x i) / t₁ - t₁ * v i
    (u, v)
  left_inv p := by
    have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.symm
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [quadCurve_ofField]; field_simp [h1, h2, hd]; ring
    · simp only [quadCurve_ofField]; field_simp [h1, h2, hd]; ring
  right_inv q := by
    have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.symm
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [quadCurve_ofField]; field_simp [h1, h2, hd]; ring
    · simp only [quadCurve_ofField]; field_simp [h1, h2, hd]; ring

/-- Single-point bijection `u ↦ C(t)` for any nonzero `t` and fixed `x, v`. -/
def quadCurve_single_equiv {s : Nat} (x v : Fin s → F) {t : F} (ht : t ≠ 0) :
    (Fin s → F) ≃ (Fin s → F) where
  toFun u := quadCurve (RingOps.ofField F) x u v t
  invFun y i := (y i - x i - t ^ 2 * v i) / t
  left_inv u := funext fun i => by simp only [quadCurve_ofField]; field_simp [ht]; ring
  right_inv y := funext fun i => by simp only [quadCurve_ofField]; field_simp [ht]; ring

/-- Reparametrization bijection `(a, t₀, v) ↦ (u, v, t₀)` with `a = C(t₀)`. -/
def pinnedCurve_reparam_equiv {s : Nat} (x : Fin s → F) :
    ((Fin s → F) × Fˣ × (Fin s → F)) ≃ ((Fin s → F) × (Fin s → F) × Fˣ) where
  toFun p := (fun i => (p.1 i - x i - (p.2.1 : F) ^ 2 * p.2.2 i) * (p.2.1 : F)⁻¹, p.2.2, p.2.1)
  invFun q := (quadCurve (RingOps.ofField F) x q.1 q.2.1 q.2.2, q.2.2, q.2.1)
  left_inv p := by
    have ht : (p.2.1 : F) ≠ 0 := p.2.1.ne_zero
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [quadCurve_ofField]; field_simp [ht]; ring
  right_inv q := by
    have ht : (q.2.2 : F) ≠ 0 := q.2.2.ne_zero
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [quadCurve_ofField]; field_simp [ht]; ring

theorem restrictQuadCurve_eval {s : Nat} (Z : MvPolynomial (Fin s) F) (x u v : Fin s → F) (t : F) :
    (restrictQuadCurve Z x u v).eval t = MvPolynomial.eval (quadCurve (RingOps.ofField F) x u v t) Z := by
  unfold restrictQuadCurve
  refine MvPolynomial.induction_on' Z (fun m c => ?_) (fun p q hp hq => by
    simp only [map_add, Polynomial.eval_add, hp, hq])
  simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Polynomial.algebraMap_eq,
    Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  unfold Finsupp.prod
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, quadCurve_ofField]

omit [DecidableEq F] in
theorem restrictQuadCurve_natDegree_le {s : Nat} (Z : MvPolynomial (Fin s) F)
    (x u v : Fin s → F) :
    (restrictQuadCurve Z x u v).natDegree ≤ 2 * Z.totalDegree := by
  unfold restrictQuadCurve
  conv_lhs => rw [Z.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  have hle_deg : m.sum (fun _ k => k) ≤ Z.totalDegree :=
    Finset.le_sup (f := fun n : Fin s →₀ Nat => n.sum fun _ k => k) hm
  have hprod : (m.prod fun i k => (Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
      Polynomial.X ^ 2 * Polynomial.C (v i)) ^ k).natDegree ≤ 2 * m.sum (fun _ k => k) := by
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.mul_sum]
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hq_deg : (Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
        Polynomial.X ^ 2 * Polynomial.C (v i)).natDegree ≤ 2 := by
      have h1 : (Polynomial.C (x i) : F[X]).natDegree ≤ 0 := by simp
      have h2 : (Polynomial.X * Polynomial.C (u i) : F[X]).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h3 : (Polynomial.X ^ 2 * Polynomial.C (v i) : F[X]).natDegree ≤ 2 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h12 : (Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) : F[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by omega)
      exact (Polynomial.natDegree_add_le _ _).trans (by omega)
    calc ((Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
            Polynomial.X ^ 2 * Polynomial.C (v i)) ^ m i).natDegree
        ≤ m i * (Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
            Polynomial.X ^ 2 * Polynomial.C (v i)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m i * 2 := Nat.mul_le_mul_left _ hq_deg
      _ = 2 * m i := Nat.mul_comm _ _
  calc (Polynomial.C (Z.coeff m) * _).natDegree
      ≤ (Polynomial.C (Z.coeff m)).natDegree +
          (m.prod fun i k => (Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
            Polynomial.X ^ 2 * Polynomial.C (v i)) ^ k).natDegree := Polynomial.natDegree_mul_le
    _ = (m.prod fun i k => (Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
            Polynomial.X ^ 2 * Polynomial.C (v i)) ^ k).natDegree := by simp
    _ ≤ 2 * m.sum (fun _ k => k) := hprod
    _ ≤ 2 * Z.totalDegree := Nat.mul_le_mul_left 2 hle_deg

end CurveAlgebra

section Probability

private def unitsEquivNz {F : Type} [Field F] : Fˣ ≃ {z : F // z ≠ 0} where
  toFun u := ⟨u.1, u.ne_zero⟩
  invFun z := Units.mk0 z.1 z.2
  left_inv _u := Units.ext rfl
  right_inv _ := rfl

private theorem card_nz_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {z : F // z ≠ 0} + 1 = Fintype.card F := by
  have h1 : Fintype.card {z : F // z ≠ 0} = (Finset.univ.filter fun z : F => z ≠ 0).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun z : F => z ≠ 0) = Finset.univ.erase 0 := by
    ext z; simp [Finset.mem_erase]
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- Exact input-independent marginal of `pinnedCurve` at any nonzero `t`. -/
theorem pinnedCurve_marginal {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s : Nat} (x a y : Fin s → F) {t : F} (ht : t ≠ 0) :
    eventCount ({z : F // z ≠ 0} × (Fin s → F))
        (fun p => pinnedCurve (RingOps.ofField F) x a p.2 p.1.1 t = y) =
      (if y = a then Fintype.card (Fin s → F) else 0) + (Fintype.card {z : F // z ≠ 0} - 1) := by
  classical
  rw [show eventCount ({z : F // z ≠ 0} × (Fin s → F)) (fun p => pinnedCurve (RingOps.ofField F) x a p.2 p.1.1 t = y) =
      ∑ t₀ : {z : F // z ≠ 0}, (Finset.univ.filter fun v : Fin s → F =>
        pinnedCurve (RingOps.ofField F) x a v t₀.1 t = y).card by
    unfold eventCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t₀ _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by by_cases h : pinnedCurve (RingOps.ofField F) x a v t₀.1 t = y <;> simp [h]]
  let tu : {z : F // z ≠ 0} := ⟨t, ht⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tu)]
  congr 1
  · have heq : ∀ v : Fin s → F, pinnedCurve (RingOps.ofField F) x a v tu.1 t = a :=
      fun v => pinnedCurve_eval_at_t₀ x a v ht
    by_cases hya : y = a
    · subst hya; simp [heq]
    · simp [heq, hya, Ne.symm hya]
  · have h1 : ∀ t₀ ∈ Finset.univ.erase tu,
        (Finset.univ.filter fun v : Fin s → F => pinnedCurve (RingOps.ofField F) x a v t₀.1 t = y).card = 1 := by
      intro t₀ ht₀
      have hne : t ≠ t₀.1 := fun e => (Finset.mem_erase.mp ht₀).1 (Subtype.ext e.symm)
      have hc : t * (t - t₀.1) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr hne)
      let vStar : Fin s → F := fun i =>
        (y i - (1 - t / t₀.1) * x i - (t / t₀.1) * a i) / (t * (t - t₀.1))
      rw [Finset.card_eq_one]
      refine ⟨vStar, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun v hv => ?_⟩⟩
      · funext i; rw [pinnedCurve_formula x a vStar t₀.2 t i]; dsimp only [vStar]
        field_simp [hc]; ring
      · have hve := (Finset.mem_filter.mp hv).2
        funext i; have hi := congrFun hve i
        rw [pinnedCurve_formula x a v t₀.2 t i] at hi
        dsimp only [vStar]; rw [eq_div_iff hc]
        linear_combination hi
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ tu), Finset.card_univ]

/-- The real-valued marginal formula `(1_{y=a})/(Q-1) + (Q-2)/((Q-1) Q^s)`. -/
theorem pinnedCurve_marginal_real {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s : Nat} (x a y : Fin s → F) {t : F} (ht : t ≠ 0) :
    let Q : ℝ := Fintype.card F
    (eventCount ({z : F // z ≠ 0} × (Fin s → F))
        (fun p => pinnedCurve (RingOps.ofField F) x a p.2 p.1.1 t = y) : ℝ) /
      Fintype.card ({z : F // z ≠ 0} × (Fin s → F)) =
      (if y = a then (1 : ℝ) else 0) / (Q - 1) + (Q - 2) / ((Q - 1) * Q ^ s) := by
  intro Q
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hu : Fintype.card {z : F // z ≠ 0} = Fintype.card F - 1 := by have := card_nz_eq (F := F); omega
  have hu_pos : (0 : ℝ) < Q - 1 := by have : (2 : ℝ) ≤ Q := Nat.cast_le.mpr hQ2; linarith
  have hQ_pos : (0 : ℝ) < Q := by linarith
  rw [pinnedCurve_marginal x a y ht, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have huc : (Fintype.card {z : F // z ≠ 0} : ℝ) = Q - 1 := by rw [hu, Nat.cast_sub (by omega)]; simp [Q]
  have hu1c : ((Fintype.card {z : F // z ≠ 0} - 1 : Nat) : ℝ) = Q - 2 := by
    rw [Nat.cast_sub (by omega), huc]; ring
  push_cast
  rw [hu1c, huc, add_div]
  congr 1
  by_cases hya : y = a
  · rw [ite_eq_left hya, ite_eq_left hya]
    field_simp [hu_pos.ne', hQ_pos.ne']
  · simp [hya]

/-- `pinnedCurveWithZero` has strictly input-independent marginal at every nonzero `t`. -/
theorem pinnedCurveWithZero_marginal_indep {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s : Nat} (x₁ x₂ a y : Fin s → F) {t : F} (ht : t ≠ 0) :
    eventCount (F × (Fin s → F))
        (fun p => pinnedCurveWithZero (RingOps.ofField F) x₁ a p.2 p.1 t = y) =
      eventCount (F × (Fin s → F))
        (fun p => pinnedCurveWithZero (RingOps.ofField F) x₂ a p.2 p.1 t = y) := by
  classical
  have hcalc : ∀ x : Fin s → F,
      eventCount (F × (Fin s → F))
        (fun p => pinnedCurveWithZero (RingOps.ofField F) x a p.2 p.1 t = y) =
        (if y = a then Fintype.card (Fin s → F) else 0) +
        eventCount ({z : F // z ≠ 0} × (Fin s → F))
          (fun p => pinnedCurve (RingOps.ofField F) x a p.2 p.1.1 t = y) := by
    intro x
    unfold eventCount
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    congr 1
    · have h0 : ∀ v : Fin s → F, pinnedCurveWithZero (RingOps.ofField F) x a v 0 t = a := fun v => by
        simp [pinnedCurveWithZero, RingOps.ofField]
      by_cases hya : y = a
      · subst hya; simp [h0]
      · simp [h0, hya, Ne.symm hya]
    · rw [← Finset.sum_coe_sort]
      let e : {z : F // z ≠ 0} ≃ (Finset.univ.erase (0 : F)) :=
        { toFun := fun z => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩⟩
          invFun := fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun v _ => ?_
      have hne : t₀.1 ≠ 0 := t₀.2
      have hpc : pinnedCurveWithZero (RingOps.ofField F) x a v t₀.1 t =
          pinnedCurve (RingOps.ofField F) x a v t₀.1 t := by
        unfold pinnedCurveWithZero
        rw [show (RingOps.ofField F).eq t₀.1 (RingOps.ofField F).zero = false from decide_eq_false hne]
        rfl
      have heval : ((e t₀).1 : F) = t₀.1 := rfl
      simp only [heval, hpc]; congr 1
  rw [hcalc x₁, hcalc x₂, pinnedCurve_marginal x₁ a y ht, pinnedCurve_marginal x₂ a y ht]

/-- Pairwise-independent Chebyshev bound for Boolean hit indicators. -/
theorem pairwise_bool_chebyshev {Ω : Type} [Fintype Ω] [Nonempty Ω] {J : Nat}
    (I : Fin J → Ω → Bool) (ρInv : Nat) (hρ : 1 ≤ ρInv)
    (hmean : ∀ j : Fin J, Fintype.card Ω ≤ ρInv * eventCount Ω (fun ω => I j ω = true))
    (hpair : ∀ i j : Fin J, i ≠ j →
      eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) * Fintype.card Ω =
        eventCount Ω (fun ω => I i ω = true) * eventCount Ω (fun ω => I j ω = true)) :
    eventCount Ω (fun ω => 2 * ρInv * (Finset.univ.filter fun j : Fin J => I j ω = true).card < J) * J ≤
      4 * ρInv ^ 2 * Fintype.card Ω := by
  classical
  let ind (j : Fin J) (ω : Ω) : ℝ := if I j ω = true then 1 else 0
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hρr : (0 : ℝ) < ρInv := Nat.cast_pos.mpr hρ
  let μ (j : Fin J) : ℝ := (∑ ω : Ω, ind j ω) / Fintype.card Ω
  have hsumX : ∀ j : Fin J, ∑ ω : Ω, ind j ω = eventCount Ω (fun ω => I j ω = true) := fun j => by
    unfold eventCount; dsimp only [ind]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext ω; simp
  have hsumXX : ∀ i j : Fin J, ∑ ω : Ω, ind i ω * ind j ω =
      eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) := fun i j => by
    unfold eventCount; dsimp only [ind]
    have hpt : ∀ ω : Ω, (if I i ω = true then (1 : ℝ) else 0) * (if I j ω = true then 1 else 0) =
        if I i ω = true ∧ I j ω = true then 1 else 0 := fun ω => by
      by_cases hi : I i ω = true <;> by_cases hj : I j ω = true <;> simp [hi, hj]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext ω; simp
  have hvar_j : ∀ j : Fin J, ∑ ω : Ω, (ind j ω - μ j) ^ 2 ≤ Fintype.card Ω := fun j => by
    have hsq : ∀ ω : Ω, ind j ω ^ 2 ≤ 1 := fun ω => by
      dsimp only [ind]; split_ifs <;> norm_num
    calc ∑ ω : Ω, (ind j ω - μ j) ^ 2
        = (∑ ω : Ω, ind j ω ^ 2) - Fintype.card Ω * μ j ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have hmid : ∑ ω : Ω, 2 * ind j ω * μ j = 2 * Fintype.card Ω * μ j ^ 2 := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
              show ∑ ω : Ω, ind j ω = Fintype.card Ω * μ j from (mul_div_cancel₀ _ hN.ne').symm]
            ring
          rw [hmid]; ring
      _ ≤ ∑ _ω : Ω, (1 : ℝ) := by
          have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hsq ω
          nlinarith [sq_nonneg (μ j)]
      _ = Fintype.card Ω := by simp
  have hcov : ∀ i j : Fin J, i ≠ j → ∑ ω : Ω, (ind i ω - μ i) * (ind j ω - μ j) = 0 := fun i j hij => by
    calc ∑ ω : Ω, (ind i ω - μ i) * (ind j ω - μ j)
        = (∑ ω : Ω, ind i ω * ind j ω) - μ j * (∑ ω : Ω, ind i ω) - μ i * (∑ ω : Ω, ind j ω) +
          Fintype.card Ω * μ i * μ j := by
          simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ = 0 := by
          have hp : (∑ ω : Ω, ind i ω * ind j ω) * Fintype.card Ω = (∑ ω : Ω, ind i ω) * (∑ ω : Ω, ind j ω) := by
            rw [hsumXX, hsumX, hsumX]; exact_mod_cast hpair i j hij
          have hxy := eq_div_of_mul_eq hN.ne' hp
          rw [hxy]; dsimp only [μ]; field_simp [hN.ne']; ring
  have hvar : ∑ ω : Ω, (∑ j : Fin J, (ind j ω - μ j)) ^ 2 ≤ J * Fintype.card Ω := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin J, ∑ ω : Ω, ∑ j : Fin J, (ind i ω - μ i) * (ind j ω - μ j)
        = ∑ i : Fin J, ∑ j : Fin J, ∑ ω : Ω, (ind i ω - μ i) * (ind j ω - μ j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin J, ∑ ω : Ω, (ind i ω - μ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hij => hcov i j hij.symm) fun h => (h (Finset.mem_univ i)).elim]
          exact Finset.sum_congr rfl fun ω _ => (sq _).symm
      _ ≤ ∑ _i : Fin J, (Fintype.card Ω : ℝ) := Finset.sum_le_sum fun i _ => hvar_j i
      _ = J * Fintype.card Ω := by simp
  have hμ_ge : ∀ j : Fin J, 1 / (ρInv : ℝ) ≤ μ j := fun j => by
    dsimp only [μ]; rw [hsumX, div_le_div_iff₀ hρr hN, one_mul]
    rw [mul_comm]; exact_mod_cast hmean j
  have hM_ge : (J : ℝ) / ρInv ≤ ∑ j : Fin J, μ j := by
    calc (J : ℝ) / ρInv = ∑ _j : Fin J, 1 / (ρInv : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j : Fin J, μ j := Finset.sum_le_sum fun j _ => hμ_ge j
  let bad := Finset.univ.filter fun ω : Ω =>
    2 * ρInv * (Finset.univ.filter fun j : Fin J => I j ω = true).card < J
  have hmarkov : (bad.card : ℝ) * ((J : ℝ) / (2 * ρInv)) ^ 2 ≤
      ∑ ω : Ω, (∑ j : Fin J, (ind j ω - μ j)) ^ 2 := by
    calc (bad.card : ℝ) * ((J : ℝ) / (2 * ρInv)) ^ 2
        = ∑ _ω ∈ bad, ((J : ℝ) / (2 * ρInv)) ^ 2 := by simp
      _ ≤ ∑ ω ∈ bad, (∑ j : Fin J, (ind j ω - μ j)) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hlt : (2 * ρInv * (Finset.univ.filter fun j : Fin J => I j ω = true).card : ℝ) < J := by
            exact_mod_cast (Finset.mem_filter.mp hω).2
          have hsum_c : ∑ j : Fin J, ind j ω = (Finset.univ.filter fun j : Fin J => I j ω = true).card := by
            dsimp only [ind]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hlt' : ∑ j : Fin J, ind j ω < (J : ℝ) / (2 * ρInv) := by
            rw [hsum_c, lt_div_iff₀ (by positivity)]; linarith
          rw [Finset.sum_sub_distrib]
          have hd : (J : ℝ) / (2 * ρInv) ≤ (∑ j : Fin J, μ j) - (∑ j : Fin J, ind j ω) := by
            have : (J : ℝ) / ρInv = (J : ℝ) / (2 * ρInv) + (J : ℝ) / (2 * ρInv) := by ring
            linarith
          have hnn : 0 ≤ (J : ℝ) / (2 * ρInv) := by positivity
          nlinarith [sq_nonneg ((∑ j : Fin J, μ j) - (∑ j : Fin J, ind j ω) - (J : ℝ) / (2 * ρInv))]
      _ ≤ ∑ ω : Ω, (∑ j : Fin J, (ind j ω - μ j)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hbad_eq : eventCount Ω (fun ω => 2 * ρInv * (Finset.univ.filter fun j : Fin J => I j ω = true).card < J) =
      bad.card := by
    unfold eventCount; congr 1; ext ω; simp [bad]
  rw [hbad_eq]
  by_cases hJ0 : J = 0
  · simp [hJ0]
  · have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ0)
    have hreal : (bad.card : ℝ) * J ≤ 4 * (ρInv : ℝ) ^ 2 * Fintype.card Ω := by
      have hc := hmarkov.trans hvar
      have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 * (ρInv : ℝ) ^ 2 by positivity)
      have hlhs : (bad.card : ℝ) * ((J : ℝ) / (2 * ρInv)) ^ 2 * (4 * (ρInv : ℝ) ^ 2) =
          (bad.card : ℝ) * J * J := by field_simp [hρr.ne']; ring
      rw [hlhs] at hmul
      nlinarith
    exact_mod_cast hreal

/-- Generic helper: pull back `eventCount` through a surjection with constant fiber size `c`. -/
private theorem eventCount_comp_uniform {α β : Type} [Fintype α] [Fintype β]
    (g : α → β) (P : β → Prop)
    (hfib : ∀ y : β, eventCount α (fun x => g x = y) * Fintype.card β = Fintype.card α) :
    eventCount α (fun x => P (g x)) * Fintype.card β = eventCount β P * Fintype.card α := by
  classical
  unfold eventCount at hfib ⊢
  have hpart : (Finset.univ.filter fun x : α => P (g x)).card =
      ∑ y ∈ Finset.univ.filter P, (Finset.univ.filter fun x : α => g x = y).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := g)
      (t := Finset.univ.filter P) fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.card_eq_sum_ones]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact (Finset.mem_filter.mp hy).2
  rw [hpart, Finset.sum_mul]
  calc ∑ y ∈ Finset.univ.filter P, (Finset.univ.filter fun x : α => g x = y).card * Fintype.card β
      = ∑ _y ∈ Finset.univ.filter P, Fintype.card α := Finset.sum_congr rfl fun y _ => by
        convert hfib y
    _ = (Finset.univ.filter P).card * Fintype.card α := by simp

private theorem proj1_uniform {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    (j : ι) (r : R) :
    eventCount (ι → R) (fun f => f j = r) * Fintype.card R = Fintype.card (ι → R) := by
  classical
  let e : (ι → R) ≃ (R × ({i : ι // i ≠ j} → R)) :=
    { toFun := fun f => (f j, fun i => f i.1)
      invFun := fun p i => if hi : i = j then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun f => funext fun i => by by_cases hi : i = j <;> simp [hi]
      right_inv := fun ⟨a, w⟩ => Prod.ext (by simp) (funext fun i => by simp [i.2]) }
  rw [eventCount_card]
  have hc : Nat.card {f : ι → R // f j = r} = Fintype.card ({i : ι // i ≠ j} → R) :=
    (Nat.card_congr (Equiv.subtypeEquiv e (q := fun p => p.1 = r) fun _ => Iff.rfl)).trans
      ((Nat.card_congr (Equiv.mk (fun p : {p : R × ({i : ι // i ≠ j} → R) // p.1 = r} => p.1.2)
        (fun w => ⟨(r, w), rfl⟩)
        (fun ⟨⟨_, _⟩, h⟩ => by dsimp only at h; subst h; rfl)
        (fun _ => rfl))).trans (Nat.card_eq_fintype_card))
  rw [hc, Fintype.card_congr e, Fintype.card_prod, Nat.mul_comm]

private theorem proj2_uniform {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Nonempty R]
    {i j : ι} (hij : i ≠ j) (r₁ r₂ : R) :
    eventCount (ι → R) (fun f => (f i, f j) = (r₁, r₂)) * Fintype.card (R × R) =
      Fintype.card (ι → R) := by
  classical
  let dflt : R := Classical.arbitrary R
  let e : (ι → R) ≃ ((R × R) × ({u : ι // u ≠ i ∧ u ≠ j} → R)) :=
    { toFun := fun f => ((f i, f j), fun u => f u.1)
      invFun := fun p u => if u = i then p.1.1 else if u = j then p.1.2 else
        if hu : u ≠ i ∧ u ≠ j then p.2 ⟨u, hu⟩ else dflt
      left_inv := fun f => funext fun u => by
        dsimp only
        by_cases h1 : u = i
        · simp [h1]
        · by_cases h2 : u = j
          · rw [ite_eq_right h1, ite_eq_left h2, h2]
          · simp [h1, h2]
      right_inv := fun ⟨⟨a, b⟩, w⟩ => Prod.ext
        (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun u => by simp [u.2.1, u.2.2]) }
  rw [eventCount_card]
  have hc : Nat.card {f : ι → R // (f i, f j) = (r₁, r₂)} = Fintype.card ({u : ι // u ≠ i ∧ u ≠ j} → R) :=
    (Nat.card_congr (Equiv.subtypeEquiv e (q := fun p => p.1 = (r₁, r₂)) fun _ => Iff.rfl)).trans
      ((Nat.card_congr (Equiv.mk (fun p : {p : (R × R) × ({u : ι // u ≠ i ∧ u ≠ j} → R) // p.1 = (r₁, r₂)} => p.1.2)
        (fun w => ⟨((r₁, r₂), w), rfl⟩)
        (fun ⟨⟨_, _⟩, h⟩ => by dsimp only at h; subst h; rfl)
        (fun _ => rfl))).trans (Nat.card_eq_fintype_card))
  rw [hc, Fintype.card_congr e, Fintype.card_prod (α := R × R), Nat.mul_comm]

private theorem eventCount_prod {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    eventCount (α × β) (fun p => P p.1 ∧ Q p.2) = eventCount α P * eventCount β Q := by
  rw [eventCount_card, eventCount_card, eventCount_card, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private theorem eventCount_eq_filter_card {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    eventCount α P = (Finset.univ.filter P).card := by
  unfold eventCount; congr 1; ext x; simp

private theorem eventCount_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    eventCount α P ≤ eventCount α Q := by
  classical
  rw [eventCount_eq_filter_card P, eventCount_eq_filter_card Q]
  exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩

private theorem eventCount_or {α : Type} [Fintype α] (P Q : α → Prop) :
    eventCount α (fun x => P x ∨ Q x) ≤ eventCount α P + eventCount α Q := by
  classical
  rw [eventCount_eq_filter_card (fun x => P x ∨ Q x), eventCount_eq_filter_card P, eventCount_eq_filter_card Q]
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
  rcases (Finset.mem_filter.mp hx).2 with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem eventCount_exists {α ι : Type} [Fintype α] [Fintype ι] (P : ι → α → Prop) :
    eventCount α (fun x => ∃ i, P i x) ≤ ∑ i, eventCount α (P i) := by
  classical
  rw [eventCount_eq_filter_card (fun x => ∃ i, P i x)]
  simp_rw [fun i => eventCount_eq_filter_card (P i)]
  refine (Finset.card_le_card fun x hx => ?_).trans Finset.card_biUnion_le
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private theorem eventCount_le_card {α : Type} [Fintype α] (P : α → Prop) :
    eventCount α P ≤ Fintype.card α := by
  classical
  rw [eventCount_eq_filter_card P]; exact Finset.card_filter_le _ _

private theorem eventCount_prod_left {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) :
    eventCount (α × β) (fun p => P p.1) = eventCount α P * Fintype.card β := by
  have h1 := eventCount_prod P (fun _ : β => True)
  have h2 : eventCount β (fun _ => True) = Fintype.card β := by simp [eventCount]
  rw [h2] at h1
  refine (le_antisymm (eventCount_mono fun _ h => ⟨h, trivial⟩) (eventCount_mono fun _ h => h.1)).trans h1

/-- Quadratic-curve hit-count bound for any weak-list algorithm `A` hitting `f`
with probability at least `1 / ρInv`. -/
theorem quadCurve_hit_bound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype R] [Nonempty R] {s B J : Nat}
    (f : (Fin s → F) → F) (A : (Fin s → F) → R → Fin B → Option F)
    (ρInv : Nat) (hρ : 1 ≤ ρInv)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (f p.1)))
    (x : Fin s → F) (pts : Fin J → F)
    (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0) :
    let Ω := ((Fin s → F) × (Fin s → F)) × (Fin J → R)
    eventCount Ω (fun ω =>
      2 * ρInv * eventCount (Fin J) (fun j : Fin J =>
        ListHits (A (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)) (ω.2 j))
          (f (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)))) < J) * J ≤
      4 * ρInv ^ 2 * Fintype.card Ω := by
  classical
  intro Ω
  let I (j : Fin J) (ω : Ω) : Bool :=
    decide (ListHits (A (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)) (ω.2 j))
      (f (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j))))
  let hitP (p : (Fin s → F) × R) : Prop := ListHits (A p.1 p.2) (f p.1)
  have hmarg : ∀ j : Fin J,
      eventCount Ω (fun ω => I j ω = true) * Fintype.card ((Fin s → F) × R) =
        eventCount ((Fin s → F) × R) hitP * Fintype.card Ω := by
    intro j
    have heq : eventCount Ω (fun ω => I j ω = true) =
        eventCount Ω (fun ω => hitP (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j), ω.2 j)) := by
      unfold eventCount; congr 1; ext ω; simp [I, hitP]
    rw [heq]
    refine eventCount_comp_uniform (fun ω : Ω => (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j), ω.2 j)) hitP ?_
    rintro ⟨y, r⟩
    have hp := eventCount_prod (fun uv : (Fin s → F) × (Fin s → F) =>
      quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j) = y) (fun rs : Fin J → R => rs j = r)
    rw [show eventCount Ω (fun ω => (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j), ω.2 j) = (y, r)) =
        eventCount ((Fin s → F) × (Fin s → F)) (fun uv => quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j) = y) *
          eventCount (Fin J → R) (fun rs => rs j = r) by
      rw [← hp]; unfold eventCount; congr 1; ext ω; simp [Prod.ext_iff]]
    have hq : eventCount ((Fin s → F) × (Fin s → F))
        (fun uv => quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j) = y) = Fintype.card (Fin s → F) := by
      let e : ((Fin s → F) × (Fin s → F)) ≃ ((Fin s → F) × (Fin s → F)) :=
        { toFun := fun uv => (quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j), uv.2)
          invFun := fun yv => ((quadCurve_single_equiv x yv.2 (hnz j)).symm yv.1, yv.2)
          left_inv := fun ⟨u, v⟩ => Prod.ext ((quadCurve_single_equiv x v (hnz j)).left_inv u) rfl
          right_inv := fun ⟨z, v⟩ => Prod.ext ((quadCurve_single_equiv x v (hnz j)).right_inv z) rfl }
      rw [eventCount_card]
      refine (Nat.card_congr (Equiv.subtypeEquiv e (q := fun p => p.1 = y) fun _ => Iff.rfl)).trans ?_
      exact (Nat.card_congr (Equiv.mk (fun p : {p : (Fin s → F) × (Fin s → F) // p.1 = y} => p.1.2)
        (fun v => ⟨(y, v), rfl⟩)
        (fun ⟨⟨_, _⟩, h⟩ => by dsimp only at h; subst h; rfl)
        (fun _ => rfl))).trans Nat.card_eq_fintype_card
    have hr := proj1_uniform j r
    rw [hq, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    calc Fintype.card (Fin s → F) * eventCount (Fin J → R) (fun rs => rs j = r) *
          (Fintype.card (Fin s → F) * Fintype.card R)
        = Fintype.card (Fin s → F) * Fintype.card (Fin s → F) *
          (eventCount (Fin J → R) (fun rs => rs j = r) * Fintype.card R) := by ring
      _ = Fintype.card (Fin s → F) * Fintype.card (Fin s → F) * Fintype.card (Fin J → R) := by rw [hr]
  have hDpos : 0 < Fintype.card ((Fin s → F) × R) := Fintype.card_pos
  have hmean : ∀ j : Fin J, Fintype.card Ω ≤ ρInv * eventCount Ω (fun ω => I j ω = true) := fun j => by
    refine Nat.le_of_mul_le_mul_right ?_ hDpos
    calc Fintype.card Ω * Fintype.card ((Fin s → F) × R)
        ≤ Fintype.card Ω * (ρInv * eventCount ((Fin s → F) × R) hitP) := Nat.mul_le_mul_left _ hhit
      _ = ρInv * (eventCount ((Fin s → F) × R) hitP * Fintype.card Ω) := by ring
      _ = ρInv * (eventCount Ω (fun ω => I j ω = true) * Fintype.card ((Fin s → F) × R)) := by rw [hmarg j]
      _ = ρInv * eventCount Ω (fun ω => I j ω = true) * Fintype.card ((Fin s → F) × R) := by ring
  have hpair : ∀ i j : Fin J, i ≠ j →
      eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) * Fintype.card Ω =
        eventCount Ω (fun ω => I i ω = true) * eventCount Ω (fun ω => I j ω = true) := by
    intro i j hij
    let g (ω : Ω) : ((Fin s → F) × R) × ((Fin s → F) × R) :=
      ((quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts i), ω.2 i),
       (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j), ω.2 j))
    have hjoint : eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) *
        Fintype.card (((Fin s → F) × R) × ((Fin s → F) × R)) =
        eventCount ((Fin s → F) × R) hitP ^ 2 * Fintype.card Ω := by
      have heq : eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) =
          eventCount Ω (fun ω => hitP (g ω).1 ∧ hitP (g ω).2) := by
        unfold eventCount; congr 1; ext ω; simp [I, hitP, g]
      rw [heq, eventCount_comp_uniform g (fun p => hitP p.1 ∧ hitP p.2) ?_, eventCount_prod, sq]
      rintro ⟨⟨y₁, r₁⟩, ⟨y₂, r₂⟩⟩
      have hp := eventCount_prod
        (fun uv : (Fin s → F) × (Fin s → F) =>
          (quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts i),
           quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j)) = (y₁, y₂))
        (fun rs : Fin J → R => (rs i, rs j) = (r₁, r₂))
      rw [show eventCount Ω (fun ω => g ω = ((y₁, r₁), (y₂, r₂))) =
          eventCount ((Fin s → F) × (Fin s → F)) (fun uv =>
            (quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts i),
             quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j)) = (y₁, y₂)) *
            eventCount (Fin J → R) (fun rs => (rs i, rs j) = (r₁, r₂)) by
        rw [← hp]; apply le_antisymm <;> refine eventCount_mono fun ω h => ?_
        · simp only [g, Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
        · simp only [g, Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩]
      have hpe : eventCount ((Fin s → F) × (Fin s → F)) (fun uv =>
            (quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts i),
             quadCurve (RingOps.ofField F) x uv.1 uv.2 (pts j)) = (y₁, y₂)) = 1 := by
        let eqv := quadCurve_pair_equiv x (hnz i) (hnz j) (fun e => hij (hinj e))
        rw [eventCount_card]
        refine (Nat.card_congr (Equiv.subtypeEquiv eqv (q := fun p => p = (y₁, y₂)) fun _ => Iff.rfl)).trans ?_
        exact Nat.card_unique
      have hr := proj2_uniform hij r₁ r₂
      rw [hpe, one_mul]
      simp only [Fintype.card_prod, Ω] at hr ⊢
      calc eventCount (Fin J → R) (fun rs => (rs i, rs j) = (r₁, r₂)) *
            (Fintype.card (Fin s → F) * Fintype.card R * (Fintype.card (Fin s → F) * Fintype.card R))
          = Fintype.card (Fin s → F) * Fintype.card (Fin s → F) *
            (eventCount (Fin J → R) (fun rs => (rs i, rs j) = (r₁, r₂)) * (Fintype.card R * Fintype.card R)) := by ring
        _ = Fintype.card (Fin s → F) * Fintype.card (Fin s → F) * Fintype.card (Fin J → R) := by rw [hr]
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hDpos hDpos) ?_
    rw [Fintype.card_prod] at hjoint
    calc eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) * Fintype.card Ω *
          (Fintype.card ((Fin s → F) × R) * Fintype.card ((Fin s → F) × R))
        = (eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) *
          (Fintype.card ((Fin s → F) × R) * Fintype.card ((Fin s → F) × R))) * Fintype.card Ω := by ring
      _ = (eventCount ((Fin s → F) × R) hitP * Fintype.card Ω) *
          (eventCount ((Fin s → F) × R) hitP * Fintype.card Ω) := by rw [hjoint]; ring
      _ = (eventCount Ω (fun ω => I i ω = true) * Fintype.card ((Fin s → F) × R)) *
          (eventCount Ω (fun ω => I j ω = true) * Fintype.card ((Fin s → F) × R)) := by rw [hmarg i, hmarg j]
      _ = _ := by ring
  have hcb := pairwise_bool_chebyshev I ρInv hρ hmean hpair
  refine (Nat.mul_le_mul_right J (eventCount_mono fun ω h => ?_)).trans hcb
  have heq_c : eventCount (Fin J) (fun j : Fin J =>
        ListHits (A (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)) (ω.2 j))
          (f (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)))) =
      (Finset.univ.filter fun j : Fin J => I j ω = true).card := by
    exact eventCount_eq_filter_card _
  rwa [← heq_c]

/-- False-root collision bound over `{t₀ : F // t₀ ≠ 0}`: at most `cap * D` nonzero values of `t₀`
satisfy `p(t₀) = q(t₀)` for some false candidate `p ≠ q` in a list of size `cap`. -/
theorem filterUniqueRoot_collision_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {D cap : Nat} (cands : Fin cap → Option (Fin (D + 1) → F)) {q : F[X]} (hq : q.natDegree ≤ D) :
    eventCount {z : F // z ≠ 0} (fun t₀ => ∃ (i : Fin cap) (p : Fin (D + 1) → F),
      cands i = some p ∧ vecToPoly p ≠ q ∧ (vecToPoly p).eval t₀.1 = q.eval t₀.1) ≤ cap * D := by
  classical
  let all := Finset.univ.filter fun t₀ : {z : F // z ≠ 0} => ∃ (i : Fin cap) (p : Fin (D + 1) → F),
    cands i = some p ∧ vecToPoly p ≠ q ∧ (vecToPoly p).eval t₀.1 = q.eval t₀.1
  let bad (i : Fin cap) : Finset {z : F // z ≠ 0} := Finset.univ.filter fun t₀ : {z : F // z ≠ 0} =>
    ∃ p : Fin (D + 1) → F, cands i = some p ∧ vecToPoly p ≠ q ∧ (vecToPoly p).eval t₀.1 = q.eval t₀.1
  have hev : eventCount {z : F // z ≠ 0} (fun t₀ => ∃ (i : Fin cap) (p : Fin (D + 1) → F),
      cands i = some p ∧ vecToPoly p ≠ q ∧ (vecToPoly p).eval t₀.1 = q.eval t₀.1) = all.card := by
    unfold eventCount; congr 1; ext t₀; simp [all]
  rw [hev]
  have hsub : all ⊆ Finset.univ.biUnion bad := by
    intro t₀ ht₀
    obtain ⟨i, p, hp, hne, hev'⟩ := (Finset.mem_filter.mp ht₀).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hne, hev'⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i : Fin cap, (bad i).card
      ≤ ∑ _i : Fin cap, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases hci : cands i with
        | none => simp [bad, hci]
        | some p =>
          by_cases hne : vecToPoly p = q
          · simp [bad, hci, hne]
          · have hdiff : vecToPoly p - q ≠ 0 := sub_ne_zero.mpr hne
            have hdeg : (vecToPoly p - q).natDegree ≤ D :=
              (Polynomial.natDegree_sub_le (vecToPoly p) q).trans
                (max_le (by have := vecToPoly_natDegree_lt p (Nat.succ_pos D); omega) hq)
            have hinj : Set.InjOn (fun t₀ : {z : F // z ≠ 0} => t₀.1) (bad i) := fun _ _ _ _ h => Subtype.ext h
            rw [← Finset.card_image_of_injOn hinj]
            have himg : (bad i).image (fun t₀ : {z : F // z ≠ 0} => t₀.1) ⊆ (vecToPoly p - q).roots.toFinset := by
              intro z hz; obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨p', hp', _, hev'⟩ := (Finset.mem_filter.mp ht₀).2
              have : p' = p := Option.some.inj (hp'.symm.trans hci); subst this
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot.def,
                Polynomial.eval_sub, sub_eq_zero]
              exact hev'
            exact (Finset.card_le_card himg).trans ((Multiset.toFinset_card_le _).trans
              ((Polynomial.card_roots' _).trans hdeg))
    _ = cap * D := by simp

end Probability

section DecoderBounds

open RandomCutSampling

/-- Helper: event bound over a product `α × β` from per-fiber bounds. -/
private theorem eventCount_prod_le {α β : Type} [Fintype α] [Fintype β]
    (P : α → β → Prop) (M K : Nat)
    (hfib : ∀ a : α, M * eventCount β (fun b => P a b) ≤ K) :
    M * eventCount (α × β) (fun p => P p.1 p.2) ≤ Fintype.card α * K := by
  classical
  have hsum : eventCount (α × β) (fun p => P p.1 p.2) = ∑ a : α, eventCount β (fun b => P a b) := by
    unfold eventCount
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hsum, Finset.mul_sum]
  exact (Finset.sum_le_sum fun a _ => hfib a).trans (by simp)

/-- Ordinary quadratic-curve Sudan list-decoding failure bound over `𝔽_{2^h}`. -/
theorem curveDecode_error_bound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype R] [Nonempty R] {s B J D W t h : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : J * B < (weightedMonomialList D W).length)
    (ρInv : Nat) (hρ : 1 ≤ ρInv) (hW : 2 * ρInv * (W + 1) ≤ J)
    (Z : MvPolynomial (Fin s) F) (hZ : 2 * Z.totalDegree ≤ D)
    (A : (Fin s → F) → R → Fin B → Option F)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (MvPolynomial.eval p.1 Z)))
    (pts : Fin J → F) (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0)
    (x : Fin s → F) :
    let Ω := (((Fin s → F) × (Fin s → F)) × (Fin J → R)) × (Fin t → F)
    prob (X := Ω) (fun ω =>
      ∀ i : Fin (W / D),
        curveDecodeValues (RingOps.ofField F) h pts
          (fun j => A (quadCurve (RingOps.ofField F) x ω.1.1.1 ω.1.1.2 (pts j)) (ω.1.2 j))
          ω.2 i ≠ some (MvPolynomial.eval x Z)) ≤
      4 * (ρInv : ℝ) ^ 2 / J + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t := by
  classical
  intro Ω
  let Ω₁ := ((Fin s → F) × (Fin s → F)) × (Fin J → R)
  have hJpos : 0 < J := by
    have : 2 * ρInv * 1 ≤ J := (Nat.mul_le_mul_left _ (Nat.succ_pos W)).trans hW
    omega
  let lists (ω₁ : Ω₁) (j : Fin J) : Fin B → Option F :=
    A (quadCurve (RingOps.ofField F) x ω₁.1.1 ω₁.1.2 (pts j)) (ω₁.2 j)
  let badHit (ω₁ : Ω₁) : Prop :=
    2 * ρInv * eventCount (Fin J) (fun j : Fin J =>
      ListHits (lists ω₁ j) (MvPolynomial.eval (quadCurve (RingOps.ofField F) x ω₁.1.1 ω₁.1.2 (pts j)) Z)) < J
  let badCZ (ω : Ω) : Prop := ¬ SudanDecodeGood D W h (curveSamples pts (lists ω.1)) ω.2
  have hsub : eventCount Ω (fun ω => ∀ i : Fin (W / D),
      curveDecodeValues (RingOps.ofField F) h pts (lists ω.1) ω.2 i ≠ some (MvPolynomial.eval x Z)) ≤
      eventCount Ω₁ badHit * Fintype.card (Fin t → F) + eventCount Ω badCZ := by
    rw [← eventCount_prod_left (β := Fin t → F) badHit]
    refine (eventCount_mono fun ω hω => ?_).trans (eventCount_or _ _)
    by_cases hb1 : badHit ω.1
    · exact Or.inl hb1
    · by_cases hb2 : badCZ ω
      · exact Or.inr hb2
      · exfalso
        have hgood : SudanDecodeGood D W h (curveSamples pts (lists ω.1)) ω.2 := Classical.not_not.mp hb2
        let q := restrictQuadCurve Z x ω.1.1.1 ω.1.1.2
        have hq : q.natDegree ≤ D := (restrictQuadCurve_natDegree_le Z x ω.1.1.1 ω.1.1.2).trans hZ
        let hitIdx := Finset.univ.filter fun j : Fin J =>
          ListHits (lists ω.1 j) (MvPolynomial.eval (quadCurve (RingOps.ofField F) x ω.1.1.1 ω.1.1.2 (pts j)) Z)
        have hevc : eventCount (Fin J) (fun j : Fin J =>
            ListHits (lists ω.1 j) (MvPolynomial.eval (quadCurve (RingOps.ofField F) x ω.1.1.1 ω.1.1.2 (pts j)) Z)) =
            hitIdx.card := by unfold eventCount; congr 1
        have hhc : W < (hitIdx.image pts).card := by
          rw [Finset.card_image_of_injective _ hinj]
          have hge : J ≤ 2 * ρInv * hitIdx.card := by rw [← hevc]; exact not_lt.mp hb1
          nlinarith
        have hBpos : 0 < B := by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le W) hhc)
          obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hz
          obtain ⟨b, _⟩ := (Finset.mem_filter.mp hj).2
          exact Fin.pos b
        have hagree : ∀ z ∈ hitIdx.image pts, ∃ r : Fin (J * B), curveSamples pts (lists ω.1) r = some (z, q.eval z) := by
          intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hj).2
          have hidx_lt : j.val * B + b.val < J * B := by
            calc j.val * B + b.val < j.val * B + B := by omega
              _ = (j.val + 1) * B := by ring
              _ ≤ J * B := Nat.mul_le_mul_right B (by omega)
          refine ⟨⟨j.val * B + b.val, hidx_lt⟩, ?_⟩
          unfold curveSamples; rw [dite_eq_left hBpos]
          have hfj : (⟨(j.val * B + b.val) / B, (Nat.div_lt_iff_lt_mul hBpos).mpr hidx_lt⟩ : Fin J) = j :=
            Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero])
          have hfb : (⟨(j.val * B + b.val) % B, Nat.mod_lt _ hBpos⟩ : Fin B) = b :=
            Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])
          dsimp only; rw [hfj, hfb, hb]
          rw [show MvPolynomial.eval (quadCurve (RingOps.ofField F) x ω.1.1.1 ω.1.1.2 (pts j)) Z = q.eval (pts j) from
            (restrictQuadCurve_eval Z x ω.1.1.1 ω.1.1.2 (pts j)).symm]
        obtain ⟨i, p, hp, hpeq⟩ := sudanDecode_complete hD hh hcard hm _ ω.2 hgood hq _ hhc hagree
        apply hω i
        unfold curveDecodeValues; rw [hp]; dsimp only
        have hp0 : p ⟨0, Nat.succ_pos D⟩ = (vecToPoly p).eval 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, vecToPoly_coeff, dite_eq_left (Nat.succ_pos D)]
        rw [hp0, hpeq, restrictQuadCurve_eval, quadCurve_zero]
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := quadCurve_hit_bound (fun y => MvPolynomial.eval y Z) A ρInv hρ hhit x pts hinj hnz
  have h2 := eventCount_prod_le (fun ω₁ : Ω₁ => fun rs : Fin t → F =>
    ¬ SudanDecodeGood D W h (curveSamples pts (lists ω₁)) rs) (2 ^ t)
    ((D + 1) * (W / D) ^ 2 * Fintype.card (Fin t → F))
    fun ω₁ => sudanDecodeGood_fail_count hD hh hcard (curveSamples pts (lists ω₁))
  unfold prob
  rw [div_le_iff₀ hΩ_pos, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have h1r : (eventCount Ω₁ badHit : ℝ) * Fintype.card (Fin t → F) ≤
      4 * (ρInv : ℝ) ^ 2 * Fintype.card Ω / J := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hJpos), Fintype.card_prod]
    have : (eventCount Ω₁ badHit : ℝ) * J ≤ 4 * (ρInv : ℝ) ^ 2 * Fintype.card Ω₁ := by exact_mod_cast h1
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin t → F))]
  have h2r : (eventCount Ω badCZ : ℝ) ≤ (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) * Fintype.card Ω / 2 ^ t := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : eventCount Ω badCZ * 2 ^ t ≤ (D + 1) * (W / D) ^ 2 * Fintype.card Ω := by
      have : Fintype.card Ω = Fintype.card Ω₁ * Fintype.card (Fin t → F) := Fintype.card_prod _ _
      rw [this]
      calc eventCount Ω badCZ * 2 ^ t = 2 ^ t * eventCount Ω badCZ := Nat.mul_comm _ _
        _ ≤ Fintype.card Ω₁ * ((D + 1) * (W / D) ^ 2 * Fintype.card (Fin t → F)) := h2
        _ = (D + 1) * (W / D) ^ 2 * (Fintype.card Ω₁ * Fintype.card (Fin t → F)) := by ring
    exact_mod_cast hnat
  have hsr : (eventCount Ω (fun ω => ∀ i : Fin (W / D),
      curveDecodeValues (RingOps.ofField F) h pts (lists ω.1) ω.2 i ≠ some (MvPolynomial.eval x Z)) : ℝ) ≤
      eventCount Ω₁ badHit * Fintype.card (Fin t → F) + eventCount Ω badCZ := by exact_mod_cast hsub
  linarith

set_option maxHeartbeats 600000 in
/-- Pinned-curve local decoder failure bound over uniform `(a, t₀, v, rs_A, rs_cz)` (with `t₀ : F`). -/
theorem localDecoder_error_bound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype R] [Nonempty R] {s B J D W t h : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : J * B < (weightedMonomialList D W).length)
    (ρInv : Nat) (hρ : 1 ≤ ρInv) (hW : 2 * ρInv * (W + 1) ≤ J)
    (Z : MvPolynomial (Fin s) F) (hZ : 2 * Z.totalDegree ≤ D)
    (A : (Fin s → F) → R → Fin B → Option F)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (MvPolynomial.eval p.1 Z)))
    (pts : Fin J → F) (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0)
    (x : Fin s → F) :
    let Q : ℝ := Fintype.card F
    let Coin := (F × (Fin s → F)) × ((Fin J → R) × (Fin t → F))
    prob (X := (Fin s → F) × Coin) (fun p =>
      localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
        (fun j => A (pinnedCurveWithZero (RingOps.ofField F) x p.1 p.2.1.2 p.2.1.1 (pts j)) (p.2.2.1 j))
        p.2.2.2 p.2.1.1 (MvPolynomial.eval p.1 Z) ≠ some (MvPolynomial.eval x Z)) ≤
      4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / (Q - 1) +
        (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / Q := by
  classical
  intro Q Coin
  let Nz := {z : F // z ≠ 0}
  let Rest := (Fin s → F) × ((Fin J → R) × (Fin t → F))
  let bad (a : Fin s → F) (t₀ : F) (v : Fin s → F) (rA : Fin J → R) (rcz : Fin t → F) : Prop :=
    localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
      (fun j => A (pinnedCurveWithZero (RingOps.ofField F) x a v t₀ (pts j)) (rA j))
      rcz t₀ (MvPolynomial.eval a Z) ≠ some (MvPolynomial.eval x Z)
  have hQ_pos : 0 < Fintype.card F := Fintype.card_pos
  have hu : Fintype.card Nz + 1 = Fintype.card F := card_nz_eq
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hu_pos : 0 < Fintype.card Nz := by omega
  let Ω₁ := (((Fin s → F) × (Fin s → F)) × (Fin J → R)) × (Fin t → F)
  have hsplit : eventCount ((Fin s → F) × Coin) (fun p => bad p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) ≤
      Fintype.card ((Fin s → F) × Rest) +
      eventCount (Ω₁ × Nz) (fun w =>
        bad (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1) w.2.1 w.1.1.1.2 w.1.1.2 w.1.2) := by
    let e0 : ((Fin s → F) × Coin) ≃ (F × ((Fin s → F) × Rest)) :=
      { toFun := fun p => (p.2.1.1, (p.1, (p.2.1.2, p.2.2)))
        invFun := fun q => (q.2.1, ((q.1, q.2.2.1), q.2.2.2))
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h0 : eventCount ((Fin s → F) × Coin) (fun p => bad p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) =
        eventCount (F × ((Fin s → F) × Rest)) (fun q => bad q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
      rw [eventCount_card, eventCount_card]
      exact Nat.card_congr (Equiv.subtypeEquiv e0 (q := fun q => bad q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) fun _ => Iff.rfl)
    rw [h0]
    have hsum : eventCount (F × ((Fin s → F) × Rest)) (fun q => bad q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
        ∑ t₀ : F, eventCount ((Fin s → F) × Rest) (fun r => bad r.1 t₀ r.2.1 r.2.2.1 r.2.2.2) := by
      unfold eventCount; simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    refine Nat.add_le_add ?_ (le_of_eq ?_)
    · exact eventCount_le_card _
    · rw [← Finset.sum_coe_sort]
      let eNz : Nz ≃ (Finset.univ.erase (0 : F)) :=
        { toFun := fun z => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩⟩
          invFun := fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eNz]
      have hre : (∑ t₀ : Nz, eventCount ((Fin s → F) × Rest) (fun r => bad r.1 t₀.1 r.2.1 r.2.2.1 r.2.2.2)) =
          eventCount (((Fin s → F) × Nz × (Fin s → F)) × ((Fin J → R) × (Fin t → F))) (fun p =>
            bad p.1.1 p.1.2.1.1 p.1.2.2 p.2.1 p.2.2) := by
        have hstep : (∑ t₀ : Nz, eventCount ((Fin s → F) × Rest) (fun r => bad r.1 t₀.1 r.2.1 r.2.2.1 r.2.2.2)) =
            eventCount (Nz × ((Fin s → F) × Rest)) (fun q => bad q.2.1 q.1.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
          unfold eventCount; simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        rw [hstep, eventCount_card, eventCount_card]
        let e' : (Nz × ((Fin s → F) × Rest)) ≃ (((Fin s → F) × Nz × (Fin s → F)) × ((Fin J → R) × (Fin t → F))) :=
          { toFun := fun q => ((q.2.1, q.1, q.2.2.1), q.2.2.2)
            invFun := fun p => (p.1.2.1, (p.1.1, (p.1.2.2, p.2)))
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact Nat.card_congr (Equiv.subtypeEquiv e'
          (q := fun p => bad p.1.1 p.1.2.1.1 p.1.2.2 p.2.1 p.2.2) fun _ => Iff.rfl)
      change (∑ t₀ : Nz, eventCount ((Fin s → F) × Rest) (fun r => bad r.1 t₀.1 r.2.1 r.2.2.1 r.2.2.2)) = _
      rw [hre]
      let eAll : (((Fin s → F) × Nz × (Fin s → F)) × ((Fin J → R) × (Fin t → F))) ≃ (Ω₁ × Nz) :=
        { toFun := fun p =>
            ((((fun i => (p.1.1 i - x i - p.1.2.1.1 ^ 2 * p.1.2.2 i) * p.1.2.1.1⁻¹, p.1.2.2), p.2.1), p.2.2), p.1.2.1)
          invFun := fun w => ((quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1, w.2, w.1.1.1.2), (w.1.1.2, w.1.2))
          left_inv := fun p => by
            refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
            have ht := p.1.2.1.2
            simp only [quadCurve_ofField]; field_simp [ht]; ring
          right_inv := fun w => by
            refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl) rfl) rfl
            have ht := w.2.2
            simp only [quadCurve_ofField]; field_simp [ht]; ring }
      rw [eventCount_card, eventCount_card]
      exact (Nat.card_congr (Equiv.subtypeEquiv eAll.symm
        (q := fun p => bad p.1.1 p.1.2.1.1 p.1.2.2 p.2.1 p.2.2) fun _ => Iff.rfl)).symm
  have hcurv_eq : ∀ (u v : Fin s → F) (t₀ : Nz) (s' : F),
      pinnedCurveWithZero (RingOps.ofField F) x (quadCurve (RingOps.ofField F) x u v t₀.1) v t₀.1 s' =
        quadCurve (RingOps.ofField F) x u v s' := by
    intro u v t₀ s'; funext i
    have hpc : pinnedCurveWithZero (RingOps.ofField F) x (quadCurve (RingOps.ofField F) x u v t₀.1) v t₀.1 s' i =
        pinnedCurve (RingOps.ofField F) x (quadCurve (RingOps.ofField F) x u v t₀.1) v t₀.1 s' i := by
      unfold pinnedCurveWithZero
      rw [show (RingOps.ofField F).eq t₀.1 (RingOps.ofField F).zero = false from decide_eq_false t₀.2]
      rfl
    rw [hpc, pinnedCurve_formula x _ v t₀.2 s' i, quadCurve_ofField, quadCurve_ofField]
    field_simp [t₀.2]; ring
  let listsU (ω₁ : Ω₁) (j : Fin J) : Fin B → Option F :=
    A (quadCurve (RingOps.ofField F) x ω₁.1.1.1 ω₁.1.1.2 (pts j)) (ω₁.1.2 j)
  let candsU (ω₁ : Ω₁) : Fin (W / D) → Option (Fin (D + 1) → F) :=
    sudanDecode (RingOps.ofField F) D W (J * B) t h ω₁.2 (curveSamples pts (listsU ω₁))
  let badHit (ω₁ : Ω₁) : Prop :=
    2 * ρInv * eventCount (Fin J) (fun j : Fin J =>
      ListHits (listsU ω₁ j) (MvPolynomial.eval (quadCurve (RingOps.ofField F) x ω₁.1.1.1 ω₁.1.1.2 (pts j)) Z)) < J
  let badCZ (ω₁ : Ω₁) : Prop := ¬ SudanDecodeGood D W h (curveSamples pts (listsU ω₁)) ω₁.2
  let badCol (ω₁ : Ω₁) (t₀ : Nz) : Prop :=
    ∃ (i : Fin (W / D)) (p : Fin (D + 1) → F),
      candsU ω₁ i = some p ∧ vecToPoly p ≠ restrictQuadCurve Z x ω₁.1.1.1 ω₁.1.1.2 ∧
      (vecToPoly p).eval t₀.1 = (restrictQuadCurve Z x ω₁.1.1.1 ω₁.1.1.2).eval t₀.1
  have hre_bound : eventCount (Ω₁ × Nz) (fun w =>
      bad (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1) w.2.1 w.1.1.1.2 w.1.1.2 w.1.2) ≤
      (eventCount Ω₁ badHit + eventCount Ω₁ badCZ) * Fintype.card Nz +
      Fintype.card Ω₁ * W := by
    have hsub : eventCount (Ω₁ × Nz) (fun w =>
        bad (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1) w.2.1 w.1.1.1.2 w.1.1.2 w.1.2) ≤
        eventCount (Ω₁ × Nz) (fun w => badHit w.1) +
        eventCount (Ω₁ × Nz) (fun w => badCZ w.1) +
        eventCount (Ω₁ × Nz) (fun w => badCol w.1 w.2) := by
      refine (eventCount_mono fun w hw => ?_).trans
        ((eventCount_or _ _).trans (Nat.add_le_add_right (eventCount_or _ _) _))
      by_cases h1 : badHit w.1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : badCZ w.1
        · exact Or.inl (Or.inr h2)
        · by_cases h3 : badCol w.1 w.2
          · exact Or.inr h3
          · exfalso
            let q := restrictQuadCurve Z x w.1.1.1.1 w.1.1.1.2
            have hq : q.natDegree ≤ D := (restrictQuadCurve_natDegree_le Z _ _ _).trans hZ
            let hitIdx := Finset.univ.filter fun j : Fin J =>
              ListHits (listsU w.1 j) (MvPolynomial.eval (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 (pts j)) Z)
            have hevc : eventCount (Fin J) (fun j : Fin J =>
                ListHits (listsU w.1 j) (MvPolynomial.eval (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 (pts j)) Z)) =
                hitIdx.card := by unfold eventCount; congr 1
            have hhc : W < (hitIdx.image pts).card := by
              rw [Finset.card_image_of_injective _ hinj]
              have := not_lt.mp h1; rw [hevc] at this; nlinarith
            have hBpos : 0 < B := by
              obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le W) hhc)
              obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hz
              obtain ⟨b, _⟩ := (Finset.mem_filter.mp hj).2; exact Fin.pos b
            obtain ⟨i, p, hp, hpeq⟩ := sudanDecode_complete hD hh hcard hm _ w.1.2
              (Classical.not_not.mp h2) hq (hitIdx.image pts) hhc fun z hz => by
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
                obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hj).2
                have hlt : j.val * B + b.val < J * B := by
                  calc j.val * B + b.val < j.val * B + B := by omega
                    _ = (j.val + 1) * B := by ring
                    _ ≤ J * B := Nat.mul_le_mul_right B (by omega)
                refine ⟨⟨j.val * B + b.val, hlt⟩, ?_⟩
                unfold curveSamples; rw [dite_eq_left hBpos]
                have hfj : (⟨(j.val * B + b.val) / B, (Nat.div_lt_iff_lt_mul hBpos).mpr hlt⟩ : Fin J) = j :=
                  Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero])
                have hfb : (⟨(j.val * B + b.val) % B, Nat.mod_lt _ hBpos⟩ : Fin B) = b :=
                  Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])
                dsimp only; rw [hfj, hfb, hb]
                rw [show MvPolynomial.eval (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 (pts j)) Z = q.eval (pts j) from
                  (restrictQuadCurve_eval Z _ _ _ (pts j)).symm]
            apply hw
            have hfn : (fun j : Fin J => A (pinnedCurveWithZero (RingOps.ofField F) x
                (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1) w.1.1.1.2 w.2.1 (pts j)) (w.1.1.2 j)) =
                listsU w.1 := funext fun j => by rw [hcurv_eq]
            change localDecoder (RingOps.ofField F) (D := D) (W := W) h pts _ w.1.2 w.2.1
              (MvPolynomial.eval (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1) Z) = some (MvPolynomial.eval x Z)
            rw [hfn]; unfold localDecoder
            rw [show (RingOps.ofField F).eq w.2.1 (RingOps.ofField F).zero = false from decide_eq_false w.2.2]
            dsimp only
            have hfilt := filterUniqueRoot_ofField (candsU w.1) w.2.1
              (MvPolynomial.eval (quadCurve (RingOps.ofField F) x w.1.1.1.1 w.1.1.1.2 w.2.1) Z) p
              ⟨i, hp⟩ (by rw [hpeq, restrictQuadCurve_eval]) fun j r hr hev => by
                by_contra hne
                exact h3 ⟨j, r, hr, fun e => hne (vecToPoly_inj (e.trans hpeq.symm)),
                  hev.trans (restrictQuadCurve_eval Z _ _ _ w.2.1).symm⟩
            rw [hpeq, restrictQuadCurve_eval, quadCurve_zero] at hfilt
            exact hfilt
    have hp1 : eventCount (Ω₁ × Nz) (fun w => badHit w.1) = eventCount Ω₁ badHit * Fintype.card Nz :=
      eventCount_prod_left badHit
    have hp2 : eventCount (Ω₁ × Nz) (fun w => badCZ w.1) = eventCount Ω₁ badCZ * Fintype.card Nz :=
      eventCount_prod_left badCZ
    have hp3 : eventCount (Ω₁ × Nz) (fun w => badCol w.1 w.2) ≤ Fintype.card Ω₁ * W := by
      have h := eventCount_prod_le badCol 1 W fun ω₁ => by
        rw [one_mul]
        exact (filterUniqueRoot_collision_bound (candsU ω₁)
          ((restrictQuadCurve_natDegree_le Z _ _ _).trans hZ)).trans (Nat.div_mul_le_self W D)
      simpa using h
    rw [add_mul]; omega
  have htot := hsplit.trans (Nat.add_le_add_left hre_bound _)
  have hcard_eq : Fintype.card ((Fin s → F) × Coin) = Fintype.card F * Fintype.card Ω₁ := by
    simp only [Coin, Ω₁, Fintype.card_prod]; ring
  have hcard_r : Fintype.card ((Fin s → F) × Rest) = Fintype.card Ω₁ := by
    simp only [Rest, Ω₁, Fintype.card_prod]; ring
  have hJpos : 0 < J := by
    have : 2 * ρInv * 1 ≤ J := (Nat.mul_le_mul_left _ (Nat.succ_pos W)).trans hW; omega
  have h1 : eventCount Ω₁ badHit * J ≤ 4 * ρInv ^ 2 * Fintype.card Ω₁ := by
    let Ω₀ := ((Fin s → F) × (Fin s → F)) × (Fin J → R)
    let badHit0 (ω₀ : Ω₀) : Prop :=
      2 * ρInv * eventCount (Fin J) (fun j : Fin J =>
        ListHits (A (quadCurve (RingOps.ofField F) x ω₀.1.1 ω₀.1.2 (pts j)) (ω₀.2 j))
          (MvPolynomial.eval (quadCurve (RingOps.ofField F) x ω₀.1.1 ω₀.1.2 (pts j)) Z)) < J
    have h0 := quadCurve_hit_bound (fun y => MvPolynomial.eval y Z) A ρInv hρ hhit x pts hinj hnz
    have hpe : eventCount Ω₁ badHit = eventCount Ω₀ badHit0 * Fintype.card (Fin t → F) :=
      eventCount_prod_left (β := Fin t → F) badHit0
    rw [hpe, Fintype.card_prod]
    calc eventCount Ω₀ badHit0 * Fintype.card (Fin t → F) * J
        = (eventCount Ω₀ badHit0 * J) * Fintype.card (Fin t → F) := by ring
      _ ≤ (4 * ρInv ^ 2 * Fintype.card Ω₀) * Fintype.card (Fin t → F) := Nat.mul_le_mul_right _ h0
      _ = 4 * ρInv ^ 2 * (Fintype.card Ω₀ * Fintype.card (Fin t → F)) := by ring
  have h2 : 2 ^ t * eventCount Ω₁ badCZ ≤ (D + 1) * (W / D) ^ 2 * Fintype.card Ω₁ := by
    let Ω₀ := ((Fin s → F) × (Fin s → F)) × (Fin J → R)
    have h0 := eventCount_prod_le (fun ω₀ : Ω₀ => fun rs : Fin t → F =>
      ¬ SudanDecodeGood D W h (curveSamples pts (listsU (ω₀, rs))) rs) (2 ^ t)
      ((D + 1) * (W / D) ^ 2 * Fintype.card (Fin t → F))
      fun ω₀ => by
        have hs := sudanDecodeGood_fail_count (D := D) (W := W) (t := t) hD hh hcard
          (curveSamples pts (fun j => A (quadCurve (RingOps.ofField F) x ω₀.1.1 ω₀.1.2 (pts j)) (ω₀.2 j)))
        exact hs
    rw [Fintype.card_prod]; exact h0.trans (le_of_eq (by ring))
  have hΩ₁_pos : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hQ1r : (0 : ℝ) < Q - 1 := by have : (2 : ℝ) ≤ Q := Nat.cast_le.mpr hQ2; linarith
  have huc : (Fintype.card Nz : ℝ) = Q - 1 := by
    have : (Fintype.card Nz : ℝ) + 1 = (Fintype.card F : ℝ) := by exact_mod_cast hu
    dsimp only [Q]; linarith
  have hule : (Fintype.card Nz : ℝ) ≤ Q := by linarith
  unfold prob
  rw [hcard_r] at htot
  rw [hcard_eq]
  have htotr : (eventCount ((Fin s → F) × Coin) (fun p => bad p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) : ℝ) ≤
      Fintype.card Ω₁ + (((eventCount Ω₁ badHit : ℝ) + eventCount Ω₁ badCZ) * Fintype.card Nz +
      Fintype.card Ω₁ * W) := by exact_mod_cast htot
  rw [Nat.cast_mul, show (Fintype.card F : ℝ) = Q from rfl, div_le_iff₀ (mul_pos hQr hΩ₁_pos)]
  have hb1 : (eventCount Ω₁ badHit : ℝ) * Fintype.card Nz ≤ (4 * (ρInv : ℝ) ^ 2 / J) * (Q * Fintype.card Ω₁) := by
    have hr : (eventCount Ω₁ badHit : ℝ) * J ≤ 4 * (ρInv : ℝ) ^ 2 * Fintype.card Ω₁ := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hJpos)]
    calc (eventCount Ω₁ badHit : ℝ) * Fintype.card Nz * J
        = ((eventCount Ω₁ badHit : ℝ) * J) * Fintype.card Nz := by ring
      _ ≤ (4 * (ρInv : ℝ) ^ 2 * Fintype.card Ω₁) * Q :=
          mul_le_mul hr hule (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hb2 : (eventCount Ω₁ badCZ : ℝ) * Fintype.card Nz ≤
      (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t * (Q * Fintype.card Ω₁) := by
    have hr : (2 : ℝ) ^ t * eventCount Ω₁ badCZ ≤ (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) * Fintype.card Ω₁ := by
      have hc : (((2 ^ t * eventCount Ω₁ badCZ : Nat) : ℝ)) ≤
          ((((D + 1) * (W / D) ^ 2 * Fintype.card Ω₁ : Nat) : ℝ)) := Nat.cast_le.mpr h2
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_mul ((D + 1) * (W / D) ^ 2)] at hc
      exact hc
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (eventCount Ω₁ badCZ : ℝ) * Fintype.card Nz * 2 ^ t
        = ((2 : ℝ) ^ t * eventCount Ω₁ badCZ) * Fintype.card Nz := by ring
      _ ≤ ((((D + 1) * (W / D) ^ 2 : Nat) : ℝ) * Fintype.card Ω₁) * Q :=
          mul_le_mul hr hule (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hb3 : (Fintype.card Ω₁ : ℝ) * W ≤ ((W : ℝ) / (Q - 1)) * (Q * Fintype.card Ω₁) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hQ1r]; nlinarith [Nat.cast_nonneg (α := ℝ) W]
  have hb4 : (Fintype.card Ω₁ : ℝ) = (1 / Q) * (Q * Fintype.card Ω₁) := by field_simp [hQr.ne']
  linarith

/-- Shared-checkpoint multi-target error bound for L3 (§A.4.1). -/
theorem sharedCheckpoint_error_bound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype R] [Nonempty R] {s B J D W t h H' : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : J * B < (weightedMonomialList D W).length)
    (ρInv : Nat) (hρ : 1 ≤ ρInv) (hW : 2 * ρInv * (W + 1) ≤ J)
    (Z : MvPolynomial (Fin s) F) (hZ : 2 * Z.totalDegree ≤ D)
    (A : (Fin s → F) → R → Fin B → Option F)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (MvPolynomial.eval p.1 Z)))
    (pts : Fin J → F) (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0)
    (ys : Fin H' → Fin s → F) :
    let Q : ℝ := Fintype.card F
    let BaseCoin := (((Fin s → F) × (Fin s → F)) × (Fin J → R)) × (Fin t → F)
    let TargetCoin := (F × (Fin s → F)) × ((Fin J → R) × (Fin t → F))
    let Ω := (Fin s → F) × BaseCoin × (Fin H' → TargetCoin)
    prob (X := Ω) (fun ω =>
      ¬ ((∃ i : Fin (W / D),
            curveDecodeValues (RingOps.ofField F) h pts
              (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
              ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z)) ∧
         ∀ m : Fin H',
            localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
              (fun j => A (pinnedCurveWithZero (RingOps.ofField F) (ys m) ω.1 (ω.2.2 m).1.2 (ω.2.2 m).1.1 (pts j))
                ((ω.2.2 m).2.1 j))
              (ω.2.2 m).2.2 (ω.2.2 m).1.1 (MvPolynomial.eval ω.1 Z) = some (MvPolynomial.eval (ys m) Z))) ≤
      4 * (H' + 1 : ℝ) * (ρInv : ℝ) ^ 2 / J +
        (H' : ℝ) * (W : ℝ) / (Q - 1) +
        (H' + 1 : ℝ) * (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t +
        (H' : ℝ) / Q := by
  classical
  intro Q BaseCoin TargetCoin Ω
  let badA (a : Fin s → F) (bc : BaseCoin) : Prop :=
    ∀ i : Fin (W / D),
      curveDecodeValues (RingOps.ofField F) h pts
        (fun j => A (quadCurve (RingOps.ofField F) a bc.1.1.1 bc.1.1.2 (pts j)) (bc.1.2 j))
        bc.2 i ≠ some (MvPolynomial.eval a Z)
  let badM (m : Fin H') (a : Fin s → F) (tc : TargetCoin) : Prop :=
    localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
      (fun j => A (pinnedCurveWithZero (RingOps.ofField F) (ys m) a tc.1.2 tc.1.1 (pts j)) (tc.2.1 j))
      tc.2.2 tc.1.1 (MvPolynomial.eval a Z) ≠ some (MvPolynomial.eval (ys m) Z)
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : eventCount Ω (fun ω => ¬ ((∃ i : Fin (W / D), curveDecodeValues (RingOps.ofField F) h pts
        (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
        ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z)) ∧ ∀ m, ¬ badM m ω.1 (ω.2.2 m))) ≤
      eventCount Ω (fun ω => badA ω.1 ω.2.1) + ∑ m : Fin H', eventCount Ω (fun ω => badM m ω.1 (ω.2.2 m)) := by
    refine (eventCount_mono fun ω hω => ?_).trans
      ((eventCount_or _ _).trans (Nat.add_le_add_left (eventCount_exists _) _))
    by_cases ha : badA ω.1 ω.2.1
    · exact Or.inl ha
    · refine Or.inr ?_
      have hex : ∃ i : Fin (W / D), curveDecodeValues (RingOps.ofField F) h pts
          (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
          ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z) := by
        unfold badA at ha; push Not at ha; exact ha
      push Not at hω; exact hω hex
  have hpA : prob (X := Ω) (fun ω => badA ω.1 ω.2.1) ≤
      4 * (ρInv : ℝ) ^ 2 / J + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t := by
    have heq : eventCount Ω (fun ω => badA ω.1 ω.2.1) =
        (∑ a : Fin s → F, eventCount BaseCoin (badA a)) * Fintype.card (Fin H' → TargetCoin) := by
      let e : Ω ≃ (((Fin s → F) × BaseCoin) × (Fin H' → TargetCoin)) :=
        { toFun := fun ω => ((ω.1, ω.2.1), ω.2.2), invFun := fun p => (p.1.1, p.1.2, p.2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have heq0 : eventCount Ω (fun ω => badA ω.1 ω.2.1) =
          eventCount (((Fin s → F) × BaseCoin) × (Fin H' → TargetCoin)) (fun p => badA p.1.1 p.1.2) := by
        rw [eventCount_card, eventCount_card]
        exact Nat.card_congr (Equiv.subtypeEquiv e (q := fun p => badA p.1.1 p.1.2) fun _ => Iff.rfl)
      rw [heq0, eventCount_prod_left (fun p : (Fin s → F) × BaseCoin => badA p.1 p.2)]
      congr 1; unfold eventCount
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    have hBC : (0 : ℝ) < Fintype.card BaseCoin := Nat.cast_pos.mpr Fintype.card_pos
    unfold prob; rw [heq, Nat.cast_mul, Nat.cast_sum, div_le_iff₀ hΩ_pos]
    have hper : ∀ a : Fin s → F, (eventCount BaseCoin (badA a) : ℝ) ≤
        (4 * (ρInv : ℝ) ^ 2 / J + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t) * Fintype.card BaseCoin := fun a =>
      (div_le_iff₀ hBC).mp (curveDecode_error_bound hD hh hcard hm ρInv hρ hW Z hZ A hhit pts hinj hnz a)
    have hsum_le : (∑ a : Fin s → F, (eventCount BaseCoin (badA a) : ℝ)) ≤
        Fintype.card (Fin s → F) * ((4 * (ρInv : ℝ) ^ 2 / J + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t) * Fintype.card BaseCoin) :=
      (Finset.sum_le_sum fun a _ => hper a).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    have hcardΩ : (Fintype.card Ω : ℝ) = Fintype.card (Fin s → F) * Fintype.card BaseCoin *
        Fintype.card (Fin H' → TargetCoin) := by simp [Ω, Fintype.card_prod, mul_assoc]
    rw [hcardΩ]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin H' → TargetCoin))]
  have hpM : ∀ m : Fin H', prob (X := Ω) (fun ω => badM m ω.1 (ω.2.2 m)) ≤
      4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / (Q - 1) + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / Q := by
    intro m
    let g (ω : Ω) : (Fin s → F) × TargetCoin := (ω.1, ω.2.2 m)
    have heq : eventCount Ω (fun ω => badM m ω.1 (ω.2.2 m)) * Fintype.card ((Fin s → F) × TargetCoin) =
        eventCount ((Fin s → F) × TargetCoin) (fun p => badM m p.1 p.2) * Fintype.card Ω := by
      refine eventCount_comp_uniform g (fun p => badM m p.1 p.2) ?_
      rintro ⟨a, tc⟩
      have hp1 : eventCount (Fin H' → TargetCoin) (fun f => f m = tc) * Fintype.card TargetCoin =
          Fintype.card (Fin H' → TargetCoin) := proj1_uniform m tc
      have hc : eventCount Ω (fun ω => g ω = (a, tc)) =
          Fintype.card BaseCoin * eventCount (Fin H' → TargetCoin) (fun f => f m = tc) := by
        have hstep : eventCount Ω (fun ω => g ω = (a, tc)) =
            eventCount ((Fin s → F) × (BaseCoin × (Fin H' → TargetCoin))) (fun ω => ω.1 = a ∧ ω.2.2 m = tc) :=
          le_antisymm (eventCount_mono fun _ h => (Prod.ext_iff.mp h)) (eventCount_mono fun _ h => Prod.ext h.1 h.2)
        rw [hstep, eventCount_prod (α := Fin s → F) (β := BaseCoin × (Fin H' → TargetCoin))
          (fun x' => x' = a) (fun p => p.2 m = tc)]
        have ha1 : eventCount (Fin s → F) (fun x' => x' = a) = 1 := by
          rw [eventCount_eq_filter_card, Finset.filter_eq']; simp
        have hp2 : eventCount (BaseCoin × (Fin H' → TargetCoin)) (fun p => p.2 m = tc) =
            eventCount BaseCoin (fun _ => True) * eventCount (Fin H' → TargetCoin) (fun f => f m = tc) :=
          (le_antisymm (eventCount_mono fun _ h => ⟨trivial, h⟩) (eventCount_mono fun _ h => h.2)).trans
            (eventCount_prod _ _)
        have htb : eventCount BaseCoin (fun _ => True) = Fintype.card BaseCoin := by simp [eventCount]
        rw [ha1, one_mul, hp2, htb]
      rw [hc]; simp only [Ω, Fintype.card_prod] at hp1 ⊢
      calc Fintype.card BaseCoin * eventCount (Fin H' → TargetCoin) (fun f => f m = tc) *
            (Fintype.card (Fin s → F) * Fintype.card TargetCoin)
          = Fintype.card (Fin s → F) * (Fintype.card BaseCoin *
            (eventCount (Fin H' → TargetCoin) (fun f => f m = tc) * Fintype.card TargetCoin)) := by ring
        _ = _ := by rw [hp1]
    have hpe : prob (X := Ω) (fun ω => badM m ω.1 (ω.2.2 m)) =
        prob (X := (Fin s → F) × TargetCoin) (fun p => badM m p.1 p.2) := by
      unfold prob
      rw [div_eq_div_iff hΩ_pos.ne' (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
      exact_mod_cast heq
    rw [hpe]
    exact localDecoder_error_bound hD hh hcard hm ρInv hρ hW Z hZ A hhit pts hinj hnz (ys m)
  have hmain : prob (X := Ω) (fun ω => ¬ ((∃ i : Fin (W / D), curveDecodeValues (RingOps.ofField F) h pts
        (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
        ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z)) ∧ ∀ m, ¬ badM m ω.1 (ω.2.2 m))) ≤
      prob (X := Ω) (fun ω => badA ω.1 ω.2.1) + ∑ m : Fin H', prob (X := Ω) (fun ω => badM m ω.1 (ω.2.2 m)) := by
    unfold prob
    rw [div_le_iff₀ hΩ_pos, add_mul, Finset.sum_mul, div_mul_cancel₀ _ hΩ_pos.ne']
    simp_rw [div_mul_cancel₀ _ hΩ_pos.ne']
    rw [← Nat.cast_sum]; exact_mod_cast hsub
  have hsumM : (∑ m : Fin H', prob (X := Ω) (fun ω => badM m ω.1 (ω.2.2 m))) ≤
      H' * (4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / (Q - 1) + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / Q) :=
    (Finset.sum_le_sum fun m _ => hpM m).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
  have heq_ev : (fun ω : Ω => ¬ ((∃ i : Fin (W / D), curveDecodeValues (RingOps.ofField F) h pts
        (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
        ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z)) ∧ ∀ m,
        localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
          (fun j => A (pinnedCurveWithZero (RingOps.ofField F) (ys m) ω.1 (ω.2.2 m).1.2 (ω.2.2 m).1.1 (pts j))
            ((ω.2.2 m).2.1 j))
          (ω.2.2 m).2.2 (ω.2.2 m).1.1 (MvPolynomial.eval ω.1 Z) = some (MvPolynomial.eval (ys m) Z))) =
      (fun ω : Ω => ¬ ((∃ i : Fin (W / D), curveDecodeValues (RingOps.ofField F) h pts
        (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
        ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z)) ∧ ∀ m, ¬ badM m ω.1 (ω.2.2 m))) := by
    funext ω; simp [badM]
  rw [heq_ev]
  have hring : (4 * (ρInv : ℝ) ^ 2 / J + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t) +
      H' * (4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / (Q - 1) + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / Q) =
      4 * (H' + 1 : ℝ) * (ρInv : ℝ) ^ 2 / J + (H' : ℝ) * (W : ℝ) / (Q - 1) +
        (H' + 1 : ℝ) * (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + (H' : ℝ) / Q := by ring
  linarith

/-- Manuscript parameter validity for Sudan list decoding (§A.1.2). -/
theorem sudan_params_valid {B D ρInv J : Nat} (hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv ≤ J) :
    let W := sudanW J ρInv
    J * B < (weightedMonomialList D W).length ∧
    2 * ρInv * (W + 1) ≤ J := by
  intro W
  have hρ_le_sq : ρInv ≤ ρInv ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left ρInv hρ
  have h1000 : 1000000 * ρInv ^ 2 ≤ J := by
    have hbd : 1 ≤ (B + 1) * (D + 1) := Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos D)
    calc 1000000 * ρInv ^ 2 = 1000000 * 1 * ρInv ^ 2 := by ring
      _ ≤ 1000000 * ((B + 1) * (D + 1)) * ρInv ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbd)
      _ ≤ J := by simpa [sudanJ, mul_assoc] using hJ
  have hdiv := Nat.div_add_mod J (4 * ρInv)
  have hmod := Nat.mod_lt J (show 0 < 4 * ρInv by omega)
  have hW_hi : 4 * ρInv * W ≤ J := by dsimp only [W, sudanW]; omega
  have hW_lo : J < 4 * ρInv * W + 4 * ρInv := by dsimp only [W, sudanW]; omega
  constructor
  · have hm := weightedMonomialList_card_ge D W hD
    have hge8 : 8 * ρInv ≤ J := by
      have h1 : 8 * ρInv ≤ 1000000 * ρInv ^ 2 := by nlinarith
      exact h1.trans h1000
    have hJ2 : J ≤ 8 * ρInv * W := by
      have : 8 * ρInv * W = 4 * ρInv * W + 4 * ρInv * W := by ring
      omega
    have hJ_big_bd : 1000000 * (B * D * ρInv ^ 2) ≤ J := by
      have hbd : B * D ≤ (B + 1) * (D + 1) := Nat.mul_le_mul (Nat.le_succ B) (Nat.le_succ D)
      calc 1000000 * (B * D * ρInv ^ 2) ≤ 1000000 * ((B + 1) * (D + 1) * ρInv ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbd)
        _ ≤ J := by simpa [sudanJ, mul_assoc] using hJ
    have hJpos : 0 < J := by
      have h1 : 1 ≤ ρInv ^ 2 := by nlinarith
      omega
    have hstep1 : 64 * ρInv ^ 2 * (2 * D) * (J * B) < J * J := by
      have hcoef : 128 * (B * D * ρInv ^ 2) < J := by omega
      calc 64 * ρInv ^ 2 * (2 * D) * (J * B) = J * (128 * (B * D * ρInv ^ 2)) := by ring
        _ < J * J := Nat.mul_lt_mul_of_pos_left hcoef hJpos
    have hstep2 : J * J ≤ 64 * ρInv ^ 2 * (2 * D) * (weightedMonomialList D W).length := by
      calc J * J ≤ (8 * ρInv * W) * (8 * ρInv * W) := Nat.mul_le_mul hJ2 hJ2
        _ = 64 * ρInv ^ 2 * W ^ 2 := by ring
        _ ≤ 64 * ρInv ^ 2 * (2 * D * (weightedMonomialList D W).length) := Nat.mul_le_mul_left _ hm
        _ = 64 * ρInv ^ 2 * (2 * D) * (weightedMonomialList D W).length := by ring
    exact Nat.lt_of_mul_lt_mul_left (hstep1.trans_le hstep2)
  · have h4 : 4 * ρInv ≤ J := by nlinarith
    have h2 : 2 * ρInv * (W + 1) = 2 * ρInv * W + 2 * ρInv := by ring
    have h4w : 4 * ρInv * W = 2 * (2 * ρInv * W) := by ring
    omega

theorem sudan_l1_error_lt {B D ρInv J Q t : Nat} (_hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv ≤ J) (hQ : 100000 * J ≤ Q - 1)
    (ht : czRounds ((D + 1) * (sudanW J ρInv / D) ^ 2) ≤ t) :
    let W := sudanW J ρInv
    4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / ((Q : ℝ) - 1) +
      (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / (Q : ℝ) < 1 / 100 := by
  intro W
  have hJ_big : 1000000 * ρInv ^ 2 ≤ J := by
    have hbd : 1 ≤ (B + 1) * (D + 1) := Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos D)
    calc 1000000 * ρInv ^ 2 = 1000000 * 1 * ρInv ^ 2 := by ring
      _ ≤ 1000000 * ((B + 1) * (D + 1)) * ρInv ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbd)
      _ ≤ J := by simpa [sudanJ, mul_assoc] using hJ
  have hJ_pos_nat : 1 ≤ J := by
    have h1 : 1 ≤ ρInv ^ 2 := by nlinarith
    omega
  have hJp : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos_nat
  have hW_le : (W : ℝ) ≤ J := Nat.cast_le.mpr (Nat.div_le_self J (4 * ρInv))
  have hQ1 : (100000 : ℝ) * J ≤ (Q : ℝ) - 1 := by
    have hQpos : 100000 * J + 1 ≤ Q := by omega
    have hr : ((100000 * J + 1 : Nat) : ℝ) ≤ Q := Nat.cast_le.mpr hQpos
    push_cast at hr; linarith
  have hQ1p : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hQp : (0 : ℝ) < Q := by linarith
  have ht2 : 10000 * ((D + 1) * (W / D) ^ 2) + 1 ≤ 2 ^ t :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) ht)
  have h1 : 4 * (ρInv : ℝ) ^ 2 / J ≤ 4 / 1000000 := by
    rw [div_le_div_iff₀ hJp (by norm_num)]
    have hc := Nat.cast_le (α := ℝ).mpr hJ_big; push_cast at hc; linarith
  have h2 : (W : ℝ) / ((Q : ℝ) - 1) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ hQ1p (by norm_num)]; linarith
  have h3 : (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hc := Nat.cast_le (α := ℝ).mpr ht2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hc
    linarith
  have h4 : 1 / (Q : ℝ) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ hQp (by norm_num)]
    have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ_pos_nat
    linarith
  linarith

theorem sudan_l3_error_lt {B D ρInv J Q t H' : Nat} (_hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv * (H' + 1) ≤ J) (hQ : 100000 * J * (H' + 1) ≤ Q - 1)
    (ht : czRounds ((H' + 1) * (D + 1) * (sudanW J ρInv / D) ^ 2) ≤ t) :
    let W := sudanW J ρInv
    4 * (H' + 1 : ℝ) * (ρInv : ℝ) ^ 2 / J + (H' : ℝ) * (W : ℝ) / ((Q : ℝ) - 1) +
      (H' + 1 : ℝ) * (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + (H' : ℝ) / (Q : ℝ) < 1 / 20 := by
  intro W
  have hJ_big : 1000000 * ρInv ^ 2 * (H' + 1) ≤ J := by
    have hbd : 1 ≤ (B + 1) * (D + 1) := Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos D)
    have h1 : 1000000 * ρInv ^ 2 ≤ sudanJ B D ρInv := by
      calc 1000000 * ρInv ^ 2 = 1000000 * 1 * ρInv ^ 2 := by ring
        _ ≤ 1000000 * ((B + 1) * (D + 1)) * ρInv ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbd)
        _ = sudanJ B D ρInv := by simp [sudanJ, mul_assoc]
    exact (Nat.mul_le_mul_right _ h1).trans hJ
  have hJ_pos_nat : 1 ≤ J := by
    have h1 : 1 ≤ 1000000 * ρInv ^ 2 := by
      have hr : 1 ≤ ρInv ^ 2 := by nlinarith
      omega
    exact (Nat.mul_pos h1 (Nat.succ_pos H')).trans_le hJ_big
  have hJp : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos_nat
  have hW_le : (W : ℝ) ≤ J := Nat.cast_le.mpr (Nat.div_le_self J (4 * ρInv))
  have hQ1 : (100000 : ℝ) * J * (H' + 1) ≤ (Q : ℝ) - 1 := by
    have hprod_pos : 0 < 100000 * J * (H' + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hJ_pos_nat) (Nat.succ_pos H')
    have hQpos : 100000 * J * (H' + 1) + 1 ≤ Q := by omega
    have hr : ((100000 * J * (H' + 1) + 1 : Nat) : ℝ) ≤ Q := Nat.cast_le.mpr hQpos
    push_cast at hr; linarith
  have hHnn : (0 : ℝ) ≤ H' := Nat.cast_nonneg H'
  have hQ1p : (0 : ℝ) < (Q : ℝ) - 1 := by nlinarith
  have hQp : (0 : ℝ) < Q := by linarith
  have ht2 : 10000 * ((H' + 1) * ((D + 1) * (W / D) ^ 2)) + 1 ≤ 2 ^ t := by
    rw [show (H' + 1) * ((D + 1) * (W / D) ^ 2) = (H' + 1) * (D + 1) * (W / D) ^ 2 by ring]
    exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) ht)
  have h1 : 4 * (H' + 1 : ℝ) * (ρInv : ℝ) ^ 2 / J ≤ 4 / 1000000 := by
    rw [div_le_div_iff₀ hJp (by norm_num)]
    have hc := Nat.cast_le (α := ℝ).mpr hJ_big; push_cast at hc; linarith
  have h2 : (H' : ℝ) * (W : ℝ) / ((Q : ℝ) - 1) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ hQ1p (by norm_num)]; nlinarith
  have h3 : (H' + 1 : ℝ) * (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hc := Nat.cast_le (α := ℝ).mpr ht2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat] at hc
    linarith
  have h4 : (H' : ℝ) / (Q : ℝ) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ hQp (by norm_num)]
    have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ_pos_nat
    nlinarith
  linarith

/-- Rejection-sampling wrapper (§A.1.2): replacing a uniform sample in `Fin d` by
`RandomCutSampling.sample e fallback t` adds at most `(1/2)^t` to any failure probability. -/
theorem rejection_sampling_error {d r b t : Nat} (e : Transcript b ≃ Fin d ⊕ Fin r)
    (size : d + r = 2 ^ b) (half : 2 * r ≤ 2 ^ b) (fallback : Fin d) (bad : Fin d → Prop) :
    prob (fun x => bad (sample e fallback t x)) ≤ prob bad + (1 / 2 : ℝ) ^ t := by
  rw [mixture e t fallback bad]
  have hf := failure e t size half
  have hf0 : 0 ≤ prob (fun x => attempt e t x = none) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb0 : 0 ≤ prob bad := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi : (indicator (bad fallback) 1 : ℝ) ≤ 1 := by
    unfold indicator; split_ifs <;> norm_num
  nlinarith

end DecoderBounds

end NPOracle.WeakList
