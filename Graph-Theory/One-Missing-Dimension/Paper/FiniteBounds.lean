import Theoretical.Witness
import Theoretical.Parity
import Mathlib.Algebra.Field.TransferInstance

/-! # The single graph and exact finite size bounds -/

noncomputable section
namespace TreeRank

theorem order_grows : StrictMono order := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold order
  rw [pow_succ 2 (k+1)]
  have ht : 0 < 2 ^ (k+1) := by positivity
  omega

theorem order_ge (k : ℕ) : 8 ≤ order k := order_grows.monotone (Nat.zero_le k)

theorem common_pos (k : ℕ) : 0 < common k := by
  have := order_ge k
  unfold common
  omega

theorem common_spec (k : ℕ) : common k + 8 = 1118 * order k := by
  have := order_ge k
  unfold common
  omega

theorem common_grows : StrictMono common := by
  intro k l h
  have := common_spec k
  have := common_spec l
  have := order_grows h
  omega

namespace Binary
open PackingToRank (transfer Vertex)

set_option synthInstance.maxSize 2048

theorem name_count : Fintype.card Name = 41 := by decide
theorem law_count : Fintype.card Law = 38 := by decide
theorem rel_count : Fintype.card Rel = 23 := by decide

theorem signal_count : Fintype.card (Signals Name Rel) = 613 := by
  simp [Signals, Aux, Split, name_count, rel_count, Fintype.card_prod]

theorem gate_count : Fintype.card (Gates Name Law Rel) = 504 := by
  simp [Gates, Laws, name_count, law_count, rel_count, Fintype.card_prod]

theorem group_count : Fintype.card Grp = 1118 := by
  rw [Fintype.card_sum, signal_count, Fintype.card_sum, gate_count, Fintype.card_unit]

theorem vertex_count : Fintype.card Vtx = 3244 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    signal_count, gate_count, Fintype.card_prod, Fintype.card_bool]

instance group_nontrivial : Nontrivial Grp :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [group_count]; decide)

instance vertex_nonempty : Nonempty Vtx :=
  Fintype.card_pos_iff.mp (by rw [vertex_count]; decide)

theorem graph_order : Fintype.card (Vertex Vtx) = 6489 := by
  rw [Fintype.card_option, Fintype.card_sum, vertex_count]

theorem graph_compl : graphᶜ = transfer board.graph := compl_compl _

theorem card_ambient (k : ℕ) : Fintype.card (Ambient k) = order k := by
  rw [ambient_size, order, ← Tree.card k, Nat.add_sub_cancel]

universe u
variable {K : Type u} [Field K] {D r : ℕ}

theorem algebraic_bound (hr : 0 < r) (h : Algebraic K (transfer board.graph) D r) :
    ∃ m : ℕ, D = 3244 * r + m ∧ r < 1118 * m ∧
      ((2 : K) = 0 → m ≤ 59 * (1118 * m - r)) := by
  by_cases hc : (2 : K) = 0
  · obtain ⟨E, _, _, _, P, rfl, hp⟩ := h
    obtain ⟨F, R, hx, hd, hs⟩ := extract (B := board) hp
    rw [vertex_count] at hd
    simp only [group_count] at hs
    have hnear : Near board F R (1118 * Module.finrank K R - r) := by
      refine ⟨hx, fun j => ?_⟩
      have := hs j
      omega
    have ht := char_two_bound hc hnear
    have hu := hs (.inr (.inr ()))
    have hv := Submodule.finrank_mono (spanCell_le board F R (.inr (.inr ())))
    exact ⟨Module.finrank K R, hd, by omega, fun _ => ht⟩
  · let := (show NeZero (2 : K) from ⟨hc⟩)
    obtain ⟨m, hd, hm⟩ := lower (obstructed K) hr h
    rw [vertex_count] at hd
    rw [group_count] at hm
    exact ⟨m,hd,hm,fun e => (hc e).elim⟩

theorem projective_bound [StarRing K] (hr : 0 < r) (h : Proj K graphᶜ D r) :
    ∃ m : ℕ, D = 3244 * r + m ∧ r < 1118 * m := by
  rw [graph_compl] at h
  obtain ⟨m, hd, hm, _⟩ := algebraic_bound hr h.algebraic
  exact ⟨m,hd,hm⟩

theorem fitting_bound (hr : 0 < r) (h : Fit K graph D r) :
    ∃ m : ℕ, D = 3244 * r + m ∧ r < 1118 * m ∧
      ((2 : K) = 0 → m ≤ 59 * (1118 * m - r)) :=
  algebraic_bound hr (Fit.algebraic (H := transfer board.graph) h)

theorem minimal_budget (k D m : ℕ) (hd : D = 3244 * common k + m)
    (hm : common k < 1118 * m) : budget k ≤ D := by
  have := common_spec k
  unfold budget
  omega

theorem projective_at (K : Type u) [Field K] [StarRing K] [NeZero (2 : K)] (k : ℕ) :
    Proj K graphᶜ (budget k) (common k) := by
  obtain ⟨P,hp,he⟩ := packing K k
  rw [group_count, card_ambient] at he
  have hr : ∑ i, (P i).rank = common k := Nat.add_right_cancel (he.trans (common_spec k).symm)
  have hh := upper hp
  rw [vertex_count, hr, card_ambient] at hh
  rw [graph_compl]
  exact hh

/-- The lower bound forces the fitting matrix constructed by factorization
to have full prescribed rank at every selected block size. -/
theorem fitting_at (K : Type u) [Field K] [NeZero (2 : K)] (k : ℕ) :
    Fit K graph (budget k) (common k) := by
  let : StarRing K := starRingOfComm
  have h := projective_at K k
  rw [graph_compl] at h
  obtain ⟨D,hd,hf⟩ := h.algebraic.fit
  obtain ⟨m,he,hm,_⟩ := fitting_bound (common_pos k) hf
  have eq := le_antisymm hd (minimal_budget k D m he hm)
  exact eq ▸ hf

end Binary
end TreeRank
end

/-! # Infima, nonattainment and exact losses on one sequence of common ranks -/

noncomputable section
namespace TreeRank
open Filter
open scoped Topology

universe u
variable {V : Type}

theorem rational_value :
    value = ((3626793 / 1118 : ℚ) : ℝ) ∧ 3244 < value ∧ value < 3245 := by
  norm_num [value]

theorem inverse_loss (k : ℕ) :
    (budget k : ℝ) / common k = value + 8 / (1118 * (common k : ℝ)) := by
  have hr : 0 < (common k : ℝ) := by exact_mod_cast common_pos k
  have he : (common k : ℝ) + 8 = 1118 * order k := by exact_mod_cast common_spec k
  unfold budget value
  push_cast
  field_simp
  linarith

theorem limit : Tendsto (fun k => (budget k : ℝ) / common k) atTop (𝓝 value) := by
  have ht : Tendsto (fun k => (common k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp common_grows.tendsto_atTop
  have hs : Tendsto (fun k => 1118 * (common k : ℝ)) atTop atTop :=
    ht.const_mul_atTop (by norm_num)
  simp_rw [inverse_loss]
  simpa only [add_zero] using (tendsto_const_nhds (x := value)).add (hs.const_div_atTop 8)

theorem gap {D r m : ℕ} (hr : 0 < r) (hd : D = 3244 * r + m) (hm : r < 1118 * m) :
    value + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have he : (r : ℝ) + 1 ≤ 1118 * m := by exact_mod_cast (show r + 1 ≤ 1118 * m from hm)
  rw [hd, value]
  push_cast
  field_simp
  linarith

theorem Sharp.at_rank {M : ℕ → ℕ → Prop} (h : Sharp M) (k : ℕ) :
    M (budget k) (common k) ∧
      (budget k : ℝ) / common k - infimum M = 8 / (1118 * (common k : ℝ)) :=
  ⟨(h.minimum k).1, by rw [h.endpoint, inverse_loss, add_sub_cancel_left]⟩

theorem sharp_of_bounds {M : ℕ → ℕ → Prop}
    (hbound : ∀ D r, 0 < r → M D r → ∃ m, D = 3244 * r + m ∧ r < 1118 * m)
    (hat : ∀ k, M (budget k) (common k)) : Sharp M := by
  have hl (D r) (hr : 0 < r) (h : M D r) :
      value + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r := by
    obtain ⟨m,hd,hm⟩ := hbound D r hr h
    exact gap hr hd hm
  have ht : ∀ x ∈ ratioSet M, value < x := by
    rintro _ ⟨D,r,hr,h,rfl⟩
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (hl D r hr h)
  have hb : BddBelow (ratioSet M) := ⟨value, fun _ h => (ht _ h).le⟩
  have hk (k) : (budget k : ℝ) / common k ∈ ratioSet M :=
    ⟨_,_,common_pos k,hat k,rfl⟩
  have hi : infimum M = value := by
    apply le_antisymm
    · exact ge_of_tendsto limit (Eventually.of_forall fun k => csInf_le hb (hk k))
    · exact le_csInf ⟨_,hk 0⟩ fun x h => (ht x h).le
  refine ⟨hi, fun h => (ht _ h).ne hi.symm, hl, fun k => ⟨hat k, ?_⟩⟩
  intro D h
  obtain ⟨m,he,hm⟩ := hbound D _ (common_pos k) h
  exact Binary.minimal_budget k D m he hm

variable [Fintype V]

theorem fit_nonempty (K : Type u) [Field K] (G : SimpleGraph V) :
    (ratioSet (Fit K G)).Nonempty := by
  classical
  refine ⟨_, _, 1, Nat.one_pos, ⟨(1 : Mat K (V × Fin 1)), ?_, ?_, rfl⟩, rfl⟩
  · intro v a b
    simp [Matrix.one_apply]
  · intro v w hvw _ a b
    simp [hvw]

theorem char_iff (K : Type u) [Field K] : (2 : K) = 0 ↔ ringChar K = 2 := by
  have h₁ : ringChar K ≠ 1 := by
    intro he
    have h := (ringChar.spec K 1).mpr (show ringChar K ∣ 1 by rw [he])
    simp at h
  simpa [Nat.dvd_prime Nat.prime_two, h₁] using ringChar.spec K 2

namespace Binary
set_option synthInstance.maxSize 2048

theorem proj_sharp (K : Type u) [Field K] [StarRing K] [NeZero (2 : K)] :
    Sharp (Proj K graphᶜ) :=
  sharp_of_bounds (fun _ _ => projective_bound) (projective_at K)

theorem fit_sharp (K : Type u) [Field K] [NeZero (2 : K)] : Sharp (Fit K graph) := by
  refine sharp_of_bounds ?_ (fitting_at K)
  intro D r hr h
  obtain ⟨m,hd,hm,_⟩ := fitting_bound hr h
  exact ⟨m,hd,hm⟩

private theorem odd_field : ∃ (K : Type u) (_ : Field K), NeZero (2 : K) := by
  let : Field (ULift.{u} ℚ) := Equiv.ulift.field
  exact ⟨ULift.{u} ℚ, inferInstance, ⟨fun h => (by decide : (2 : ℚ) ≠ 0) (congrArg ULift.down h)⟩⟩

theorem all_sharp : Sharp (AnyFit.{u} graph) := by
  apply sharp_of_bounds
  · rintro D r hr ⟨K, _, h⟩
    obtain ⟨m,hd,hm,_⟩ := fitting_bound hr h
    exact ⟨m,hd,hm⟩
  · intro k
    obtain ⟨K, _, _⟩ := odd_field.{u}
    exact ⟨K, inferInstance, fitting_at K k⟩

theorem all_lower (K : Type u) [Field K] : value ≤ haemers K graph := by
  apply le_csInf (fit_nonempty K graph)
  rintro _ ⟨D,r,hr,h,rfl⟩
  exact (le_add_of_nonneg_right (by positivity)).trans
    (all_sharp.{u}.lower D r hr ⟨K, inferInstance, h⟩)

theorem across_eq : across.{u} graph = value := by
  obtain ⟨K,_,_⟩ := odd_field.{u}
  let S := {x : ℝ | ∃ (F : Type u) (_ : Field F), haemers F graph = x}
  have he : value ∈ S := ⟨K, inferInstance, (fit_sharp K).endpoint⟩
  have hl : value ∈ lowerBounds S := by
    rintro _ ⟨F,_,rfl⟩
    exact all_lower F
  exact le_antisymm (csInf_le ⟨value,hl⟩ he) (le_csInf ⟨value,he⟩ hl)

theorem char_two_gap (K : Type u) [Field K] (hc : ringChar K = 2) :
    value < 3244 + 59 / 65961 ∧ 3244 + 59 / 65961 ≤ haemers K graph := by
  refine ⟨by norm_num [value], le_csInf (fit_nonempty K graph) ?_⟩
  rintro _ ⟨D,r,hr,h,rfl⟩
  obtain ⟨m,hd,hm,h₂⟩ := fitting_bound hr h
  have ht := h₂ ((char_iff K).mpr hc)
  have hs : 59 * (r : ℝ) ≤ 65961 * m :=
    by exact_mod_cast (show 59 * r ≤ 65961 * m by omega)
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [hd]
  push_cast
  field_simp
  linarith

end Binary
end TreeRank
end
