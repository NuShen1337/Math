import Theoretical.Inverse.Dimension.RankCalculus
import Theoretical.Inverse.Dimension.EqualizeMap

/-! # Orthogonal sums and their trace deficits -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable {F : I → R}

theorem Family.select (h : Family F) (s : Finset I) {i : I} (hi : i ∈ s) :
    (∑ j ∈ s, F j) * F i = F i := by
  rw [sum_mul,sum_eq_single_of_mem i hi (fun j _ hj => h.disj j i hj),sq (h.proj i)]

theorem Family.total (h : Family F) (s : Finset I) :
    IsStarProjection (∑ i ∈ s, F i) := by
  refine ⟨show (∑ i ∈ s, F i)*(∑ i ∈ s, F i)=_ by
    rw [mul_sum]; exact sum_congr rfl fun _ hi => h.select s hi,
    show star (∑ i ∈ s, F i)=_ by
    rw [star_sum]; exact sum_congr rfl fun i _ => sa (h.proj i)⟩

theorem Family.cap (h : Family F) (D : Scale R) (s : Finset I) :
    ∑ i ∈ s, D.tr (F i) ≤ 1 := by
  rw [← map_sum,← D.unit]
  exact D.le (.one _) (h.total _) (one_mul _)

theorem Family.full (h : Family F) (D : Scale R) (s : Finset I)
    (he : ∑ i ∈ s, D.tr (F i) = 1) : ∑ i ∈ s, F i = 1 := by
  rw [← map_sum] at he
  exact (D.tr_eq (.one _) (h.total _) (one_mul _) (D.unit.trans he.symm)).symm

theorem Family.sub {G : I → R} (h : Family F) (g : ∀ i, IsStarProjection (G i))
    (e : ∀ i, F i * G i = G i) : Family G :=
  ⟨g,fun i j hij => kill (flip (h.proj i) (g i) (e i)) (e j) (h.disj i j hij)⟩

end BoundaryDomains.Free
