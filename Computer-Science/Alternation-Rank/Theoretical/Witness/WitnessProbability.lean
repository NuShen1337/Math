import Theoretical.Witness.HiddenWitness
import Theoretical.Witness.ProbabilityModel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace NPOracle

variable {labels marks : Nat}

theorem observation_iff_active_agreement (active : Fin labels → Prop)
    (x y : Witnesses labels marks) :
    (∀ addr, Marked active x addr ↔ Marked active y addr) ↔
      ∀ i, active i → x i = y i := by
  constructor
  · intro h i hi
    have hx : Marked active x (i, x i) := ⟨hi, rfl⟩
    exact ((h _).mp hx).2.symm
  · intro h a
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨ha, (h _ ha).symm.trans hx⟩
    · rintro ⟨ha, hy⟩
      exact ⟨ha, (h _ ha).trans hy⟩

/-- Unseen labels retain their full product space after conditioning. -/
noncomputable def unseenWitnessProduct (active : Fin labels → Prop) (z₀ : Witnesses labels marks) :
    ObservedWitnesses active z₀ ≃ ({ i : Fin labels // ¬ active i } → Fin marks) := by
  classical
  refine
    { toFun := fun z i => z.val i
      invFun := fun y => ⟨fun i => if hi : active i then z₀ i else y ⟨i, hi⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi
    simp [hi]
  · intro z
    apply Subtype.ext
    funext i
    by_cases hi : active i
    · simpa [hi] using (z.property i hi).symm
    · simp [hi]
  · intro y
    funext i
    simp [i.property]

theorem observation_card (active : Fin labels → Prop) (z₀ : Witnesses labels marks) :
    Nat.card (ObservedWitnesses active z₀) = marks ^ Nat.card { i : Fin labels // ¬ active i } := by
  classical
  let : Fintype {i : Fin labels // ¬ active i} := Fintype.ofFinite _
  rw [Nat.card_congr (unseenWitnessProduct active z₀), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

private def replaceWitness (active : Fin labels → Prop) {z₀ : Witnesses labels marks}
    {i : Fin labels} (hi : ¬ active i) (m : Fin marks) (z : ObservedWitnesses active z₀) :
    ObservedWitnesses active z₀ :=
  ⟨Function.update z.val i m, fun j hj => by
    have he : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne he]
    exact z.property j hj⟩

/-- Conditional on the actual oracle, every value of one inactive witness has the same fiber. -/
noncomputable def observedCoordinate
    (active : Fin labels → Prop) (z₀ : Witnesses labels marks) (a : Address labels marks)
    (hi : ¬ active a.1) :
    ObservedWitnesses active z₀ ≃ Fin marks ×
      { z : ObservedWitnesses active z₀ // NewlyMarked active z.val a } where
  toFun z := (z.val a.1, ⟨replaceWitness active hi a.2 z, hi, Function.update_self _ _ _⟩)
  invFun p := replaceWitness active hi p.1 p.2.val
  left_inv z := by
    apply Subtype.ext
    funext i
    by_cases he : i = a.1 <;> simp [replaceWitness, he]
  right_inv p := by
    obtain ⟨m, z, _, hz⟩ := p
    apply Prod.ext
    · simp [replaceWitness]
    · apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases he : i = a.1 <;> simp [replaceWitness, he, hz]

theorem observed_collision_card (active : Fin labels → Prop) (z₀ : Witnesses labels marks)
    (a : Address labels marks) :
    marks * Nat.card { z : ObservedWitnesses active z₀ // NewlyMarked active z.val a } ≤
      Nat.card (ObservedWitnesses active z₀) := by
  classical
  by_cases ha : active a.1
  · have : IsEmpty { z : ObservedWitnesses active z₀ // NewlyMarked active z.val a } :=
      ⟨fun z => z.property.1 ha⟩
    simp
  · rw [Nat.card_congr (observedCoordinate active z₀ a ha), Nat.card_prod, Nat.card_fin]

theorem eventCount_card (α : Type) [Fintype α] (P : α → Prop) :
    eventCount α P = Nat.card {x : α // P x} := by
  classical
  let : Fintype {x : α // P x} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  symm
  exact Fintype.card_of_subtype (Finset.univ.filter P) (by simp)

theorem eventCount_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    eventCount α P ≤ eventCount α Q := by
  classical
  unfold eventCount
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

private theorem scaled_finite_union {α β : Type} [Fintype α]
    (ts : List β) (hit : α → β → Prop) (d : Nat)
    (h : ∀ t ∈ ts, d * eventCount α (fun a => hit a t) ≤ Fintype.card α) :
    d * eventCount α (fun a => ∃ t ∈ ts, hit a t) ≤ ts.length * Fintype.card α := by
  classical
  let block (t : β) := @Finset.filter α (fun a => hit a t) (fun _ => Classical.propDecidable _) Finset.univ
  let event := @Finset.filter α (fun a => ∃ t ∈ ts, hit a t)
    (fun _ => Classical.propDecidable _) Finset.univ
  have hu : event = ts.toFinset.biUnion block := by
    ext a
    simp [event, block]
  change d * event.card ≤ ts.length * Fintype.card α
  rw [hu]
  calc
    d * (ts.toFinset.biUnion block).card ≤ d * ∑ t ∈ ts.toFinset, (block t).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ t ∈ ts.toFinset, d * (block t).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _ ∈ ts.toFinset, Fintype.card α := by
      apply Finset.sum_le_sum
      intro t ht
      exact h t (List.mem_toFinset.mp ht)
    _ ≤ ts.length * Fintype.card α := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le ts)

/-- M2 on the whole conditional sample space. The actual oracle at F is fixed,
so its chosen accepting branch works for every observation-compatible secret. -/
theorem hidden_witness_conditional_mismatch
    {S : Type} {le : S → S → Prop} {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks)
    (branches : List (Address labels marks × Bool) → Prop)
    (br : List (Address labels marks × Bool)) (hbr : branches br)
    (ha : AcceptsBranch (Marked (active F) z₀) br) :
    marks * Nat.card {z : ObservedWitnesses (active F) z₀ //
        ¬ SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z.val)) F}
      ≤ br.length * Nat.card (ObservedWitnesses (active F) z₀) := by
  classical
  let Ω := ObservedWitnesses (active F) z₀
  let bad (z : Ω) :=
    ¬ SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z.val)) F
  let hit (z : Ω) (a : Address labels marks × Bool) := NewlyMarked (active F) z.val a.1
  have hcover (z : Ω) (hb : bad z) : ∃ a ∈ br, hit z a := by
    have haccept : AcceptsBranch (Marked (active F) z.val) br := fun a hmem =>
      ((observation_iff_active_agreement _ _ _).mpr z.property a.1).trans (ha a hmem)
    exact mismatch_hits_accepting_branch (le := le) (active := active) hm hbr haccept hb
  have hcollision : ∀ a ∈ br, marks * eventCount Ω (fun z => hit z a) ≤ Fintype.card Ω := by
    intro a _
    rw [eventCount_card, ← Nat.card_eq_fintype_card]
    exact observed_collision_card (active F) z₀ a.1
  change marks * Nat.card {z : Ω // bad z} ≤ br.length * Nat.card Ω
  rw [← eventCount_card, Nat.card_eq_fintype_card]
  have hsub := eventCount_mono hcover
  exact Nat.le_trans (Nat.mul_le_mul_left _ hsub) (scaled_finite_union br hit marks hcollision)

theorem uniformPrior_nonneg {Ω : Type} [Fintype Ω] (z : Ω) : 0 ≤ uniformPrior Ω z :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem uniformPrior_total (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    ∑ z, uniformPrior Ω z = 1 := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [uniformPrior, hc]

theorem uniformPrior_event {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ z, uniformPrior Ω z * (@ite ℝ (P z) (Classical.propDecidable _) 1 0)) =
      (eventCount Ω P : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold uniformPrior eventCount
  rw [← Finset.mul_sum]
  have he : (∑ z, if P z then (1 : ℝ) else 0) =
      ∑ _ ∈ (Finset.univ : Finset Ω).filter P, (1 : ℝ) := by
    rw [Finset.sum_filter]
  rw [he]
  simp [div_eq_mul_inv, mul_comm]

private noncomputable def witnessSpaceSplit {labels marks : Nat} (active : Fin labels → Prop) :
    Witnesses labels marks ≃
      (({i : Fin labels // active i} → Fin marks) × ({i : Fin labels // ¬ active i} → Fin marks)) := by
  classical
  refine
    { toFun := fun z => (fun i => z i.val, fun i => z i.val)
      invFun := fun p i => if hi : active i then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    funext i
    by_cases h : active i <;> simp [h]
  · intro p
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]

theorem lift_observed_average {labels marks : Nat} (active : Fin labels → Prop)
    (hmarks : 0 < marks) (f : Witnesses labels marks → ℝ) (bound : ℝ)
    (hf : ∀ z₀, ∑ z : ObservedWitnesses active z₀, uniformPrior _ z * f z.val ≤ bound) :
    ∑ z, uniformPrior _ z * f z ≤ bound := by
  classical
  let A := {i : Fin labels // active i} → Fin marks
  let U := {i : Fin labels // ¬ active i} → Fin marks
  let e : Witnesses labels marks ≃ A × U := witnessSpaceSplit active
  let u₀ : U := fun _ => ⟨0, hmarks⟩
  let z₀ (a : A) := e.symm (a, u₀)
  let cond (a : A) := unseenWitnessProduct active (z₀ a)
  have joined (a : A) (u : U) : ((cond a).symm u).val = e.symm (a, u) := by
    funext i
    change (if hi : active i then z₀ a i else u ⟨i, hi⟩) =
      (if hi : active i then a ⟨i, hi⟩ else u ⟨i, hi⟩)
    by_cases h : active i <;> simp [h, z₀, e, witnessSpaceSplit]
  have hsplit : Fintype.card (Witnesses labels marks) = Fintype.card A * Fintype.card U :=
    (Fintype.card_congr e).trans (Fintype.card_prod A U)
  have hcond (a : A) : Fintype.card (ObservedWitnesses active (z₀ a)) = Fintype.card U :=
    Fintype.card_congr (cond a)
  have hinner (a : A) : ∑ u : U, uniformPrior U u * f (e.symm (a, u)) ≤ bound := by
    simpa only [← (Equiv.sum_comp (cond a).symm _), uniformPrior, hcond a, joined a] using hf (z₀ a)
  have hn : Nonempty A := ⟨fun _ => ⟨0, hmarks⟩⟩
  calc
    _ = ∑ p : A × U, (uniformPrior A p.1 * uniformPrior U p.2) * f (e.symm p) := by
      rw [← (Equiv.sum_comp e.symm)]
      apply Finset.sum_congr rfl
      intro p _
      simp only [uniformPrior, hsplit, Nat.cast_mul, mul_inv_rev, mul_comm]
    _ = ∑ a : A, uniformPrior A a * (∑ u : U, uniformPrior U u * f (e.symm (a, u))) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a : A, uniformPrior A a * bound :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (uniformPrior_nonneg a)
    _ = bound := by rw [← Finset.sum_mul, uniformPrior_total A, one_mul]

end NPOracle
