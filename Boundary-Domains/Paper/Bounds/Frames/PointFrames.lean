import Paper.Bounds.Frames.SymmetricFrames
import Theoretical.Bounds.Distances.Color
import Theoretical.Bounds.Distances.ColorEnergy

/-! # Compression of points with exact groups -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix

variable {V W : Type*} [Fintype W] {m d s Δ : ℕ} {ε Φ : ℝ}

theorem radial_points (X : V → Block ℝ d 1) (g : V → W) (S : W → Finset W)
    (T : Finset (W × W)) (hc : Covers S T) (hS : ∀ w, (S w).card ≤ 1+s*Δ)
    (hr : ∀ w, groupRank (r := fun _ => 1) X g w ≤ s)
    (hp : 0 < Φ) (he : 0 < ε) (hx : ∀ v, energy (X v) ≤ Φ^2) :
    ∃ Y : V → Block ℝ (radialBudget s Δ Φ ε) 1,
      (∀ u v, g u = g v → energy (Y u - Y v) = energy (X u - X v)) ∧
      ∀ u v, (g u,g v) ∈ T → |energy (Y u - Y v) - energy (X u - X v)| ≤ ε/2 := by
  have hm : ((s * (1 + s*Δ) : ℕ) : ℝ)*(1 + 1/(ε/(4*Φ^2))) ≤
      (radialBudget s Δ Φ ε : ℝ) := by
    rw [div_div_eq_mul_div, one_mul]
    exact Nat.le_ceil _
  obtain ⟨Y,θ,_,hh,ht⟩ := grouped_blocks (r := fun _ => 1) X g S T hc
    (group_load hr hS) (by positivity : 0 < ε/(4*Φ^2)) hm
  have hz (u v : V) (h : g u = g v) : pair (Y u) (Y v) = pair (X u) (X v) :=
    congrArg (fun A : Block ℝ 1 1 => RCLike.re A.trace) (hh u v h)
  have hE (u : V) : energy (Y u) = energy (X u) := hz u u rfl
  refine ⟨Y,fun u v h => ?_,fun u v h => ?_⟩
  · rw [energy_diff,energy_diff,hE,hE,hz u v h]
  · obtain ⟨hl,hu,ht'⟩ := ht u v h
    apply radial_distance hp (hx u) (hx v) (hE u) (hE v) hl hu
    change (Y u)ᴴ * Y v = θ (g u,g v) • ((X u)ᴴ * X v) at ht'
    unfold pair
    rw [ht', trace_smul]
    rfl

theorem exact_color_points (X : V → Block ℝ d 1) (g : V → W)
    (S : W → Finset W) (T : Finset (W × W)) (hc : Covers S T)
    (hS : ∀ w, (S w).card ≤ 1+s*Δ) (hr : ∀ w, groupRank (r := fun _ => 1) X g w ≤ s)
    (hp : 0 < Φ) (he : 0 < ε) (hx : ∀ v, energy (X v) ≤ Φ^2) :
    ∃ Y : V → Block ℝ (radialBudget s Δ Φ ε + (s*Δ + 1)) 1,
      (∀ u v, g u = g v → energy (Y u - Y v) = energy (X u - X v)) ∧
      ∀ u v, (g u,g v) ∈ T → 1 ≤ energy (X u - X v) →
        energy (X u - X v) ≤ energy (Y u - Y v) ∧
        energy (Y u - Y v) ≤ (1+ε)^2 * energy (X u - X v) := by
  obtain ⟨Y,hh,ht⟩ := radial_points X g S T hc hS hr hp he hx
  obtain ⟨c,hc'⟩ := group_colors hc hS
  refine ⟨fun v => withColor (Y v) (c (g v)) ε,fun u v h => ?_,fun u v h hl => ?_⟩
  · rw [withColor_energy _ _ _ _ he.le, ite_eq_left (congrArg c h),add_zero,hh _ _ h]
  · rw [withColor_energy _ _ _ _ he.le]
    by_cases hu : g u = g v
    · rw [ite_eq_left (congrArg c hu),add_zero,hh _ _ hu]
      exact ⟨le_rfl,le_mul_of_one_le_left (energy_nonneg _) (by nlinarith)⟩
    rw [ite_eq_right (hc' _ h hu)]
    exact corrected_squared hl he.le (ht _ _ h)

/-- Volume III, Proposition 4.2. The hard groups and the soft edges
are given as lists. Both output inequalities are in squared lengths. -/
theorem no_contraction (X : V → Block ℝ d 1) (g : V → W)
    (C : W → Finset V) (N : V → Finset V) (E : Finset (V × V))
    (hc : ∀ v, v ∈ C (g v)) (hs : ∀ w, (C w).card ≤ s) (hN : ∀ v, (N v).card ≤ Δ)
    (hE : ∀ e ∈ E, e.1 ∈ N e.2 ∧ e.2 ∈ N e.1) (hp : 0 < Φ) (he : 0 < ε)
    (hx : ∀ u v, u ≠ v → 1 ≤ energy (X u - X v) ∧ energy (X u - X v) ≤ Φ^2) :
    ∃ Y : V → Block ℝ (radialBudget s Δ Φ ε + (s*Δ + 1)) 1,
      (∀ u v, g u = g v → energy (Y u - Y v) = energy (X u - X v)) ∧
      ∀ e ∈ E, energy (X e.1 - X e.2) ≤ energy (Y e.1 - Y e.2) ∧
        energy (Y e.1 - Y e.2) ≤ (1+ε)^2 * energy (X e.1 - X e.2) := by
  cases isEmpty_or_nonempty V with
  | inl hem => exact ⟨fun _ => 0,fun u => isEmptyElim u,fun e => isEmptyElim e.1⟩
  | inr h =>
    obtain ⟨a⟩ := h
    obtain ⟨S,T,hc',hS,hT⟩ := group_neighborhoods g C N E hc hs hN hE
    let Z := fun v => X v - X a
    have hZ (v : V) : energy (Z v) ≤ Φ^2 := by
      by_cases h : v = a
      · simp only [Z,h,sub_self,(energy_zero _).mpr rfl]
        exact sq_nonneg _
      exact (hx v a h).2
    have hr (w : W) : groupRank (r := fun _ => 1) Z g w ≤ s := by
      simpa using group_rank_le (r := fun _ => 1) Z g C hc hs (R := 1) (fun _ => le_rfl) w
    obtain ⟨Y,hh,ht⟩ := exact_color_points Z g S T hc' hS hr hp he hZ
    have hdiff (u v) : Z u - Z v = X u - X v := sub_sub_sub_cancel_right _ _ _
    simp only [hdiff] at hh ht
    refine ⟨Y,hh,?_⟩
    rintro ⟨u,v⟩ huv
    by_cases h : u = v
    · subst v; simp [(energy_zero _).mpr rfl]
    exact ht u v (hT _ huv) (hx u v h).1

end BoundaryDomains.Bounds
