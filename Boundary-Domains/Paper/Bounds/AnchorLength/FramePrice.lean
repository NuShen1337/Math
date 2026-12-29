import Paper.Bounds.MarkedFrames.NormalizedTrace

/-! # Keeping the anchor dimensions strictly decreases every positive trace score -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {A : Chart (Index r) B} {Y : Points (Index r) B m}
  {P : Projections V d} [Fintype V]

theorem Represents.anchor_penalty (h : Represents A b Y P) (hb : 0 < B)
    (hr : 0 < ∑ v, r v) :
    (∑ v, (r v:ℝ))/((B:ℝ)+d) < (∑ v, ((P v).rank:ℝ))/(d:ℝ) := by
  have hd := h.positive_dimension hr
  rw [h.sum_rank]
  have hx : 0 < ∑ v, (r v:ℝ) := by exact_mod_cast hr
  exact div_lt_div_of_pos_left hx (Nat.cast_pos.mpr hd)
    (lt_add_of_pos_left _ (Nat.cast_pos.mpr hb))

theorem bounded_profiles (V : Type) [Fintype V] (d : ℕ) :
    Set.Finite {r : V → ℕ | ∀ v, r v ≤ d} := by
  let f := fun s : V → Fin (d+1) => fun v => (s v).val
  refine (Set.finite_range f).subset ?_
  intro r hr
  exact ⟨fun v => ⟨r v,Nat.lt_succ_of_le (hr v)⟩,rfl⟩

end BoundaryDomains.Bounds.Anchor
