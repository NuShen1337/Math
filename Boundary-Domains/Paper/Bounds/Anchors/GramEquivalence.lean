import Paper.Bounds.Anchors.ReadPoints
import Paper.Bounds.Anchors.BuildPoints

/-! # Equivalence of every prescribed edge test after scaling its tolerance -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {A : Chart V B} {Y : Points V B m} {g : V → Space d}

theorem scaled_test (hb : 0 < b)
    (he : ∀ v w i j, ‖Y.data v i-Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j)
    (v w : V) (i j : Bool) :
    |change A b Y (M v w) v w i j| ≤ scale b δ v w ↔ |⟪g v,g w⟫_ℝ - M v w| ≤ δ v w := by
  rw [change_target (he v w i j),abs_change,scale]
  exact mul_le_mul_iff_right₀ (by positivity)

theorem point_to_gram (hb : 0 < b) (h : Tested A b E M (scale b δ) s Y) :
    B ≤ m ∧ m-B ∈ gramOrders E M δ := by
  obtain ⟨hle,g,hg,he⟩ := read_points hb h.1
  exact ⟨hle,g,hg,fun v w hv =>
    (scaled_test hb he v w _ _).mp (h.2 v w hv)⟩

theorem gram_to_point (A : Chart V B) (s : V → V → Bool × Bool)
    (hb : 0 < b) (h : Gram E M δ g) :
    B+d ∈ pointOrders A b E M (scale b δ) s := by
  obtain ⟨Y,hy,he⟩ := build_points A b h.1
  exact ⟨Y,hy,fun v w hv =>
    (scaled_test hb he v w _ _).mpr (h.2 v w hv)⟩

theorem orders_iff (A : Chart V B) (s : V → V → Bool × Bool) (hb : 0 < b) :
    m ∈ pointOrders A b E M (scale b δ) s ↔ B ≤ m ∧ m-B ∈ gramOrders E M δ := by
  constructor
  · rintro ⟨Y,hY⟩
    exact point_to_gram hb hY
  rintro ⟨hm,g,hg⟩
  have hh := gram_to_point A s hb hg
  rwa [Nat.add_sub_of_le hm] at hh

end BoundaryDomains.Bounds.Anchor
