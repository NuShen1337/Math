import Statement.Inverse.Timetable.SegmentData
import Theoretical.Inverse.Timetable.TimesCover

/-! # A common multiple accommodates every witness in the prefix -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {f : ℕ → Op V} {g : Core → Square d} {T : ℕ → ℕ} {l j i : ℕ} {z : ℝ}

theorem Supplies.prefix_multiples (h : Supplies F f T u s) (hr : 0 < r) (n : ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∀ d : ℕ, 0 < d → a ∣ d → ∃ g : ℕ → Core → Square d,
      ∀ i < n, Realizes F f (start T i) (duration T i) s r (u i) (g i) := by
  choose m hm hh using fun i => h i r hr
  let a := ∏ i ∈ range n, m i
  have ha : 0 < a := prod_pos (fun i _ => hm i)
  refine ⟨a, ha, ?_⟩
  intro d hd hv
  have witnesses (i : ℕ) : ∃ g : Core → Square d, i < n →
      Realizes F f (start T i) (duration T i) s r (u i) g := by
    by_cases hi : i<n
    · obtain ⟨g,hg⟩ := hh i d hd (dvd_trans (dvd_prod_of_mem m (mem_range.mpr hi)) hv)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun hi' => (hi hi').elim⟩
  choose g hg using witnesses
  exact ⟨g,hg⟩

theorem Supplies.prefix (h : Supplies F f T u s) (hr : 0 < r) (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ℕ → Core → Square d,
      ∀ i < n, Realizes F f (start T i) (duration T i) s r (u i) (g i) := by
  obtain ⟨d,hd,hg⟩ := h.prefix_multiples hr n
  exact ⟨d,hd,hg d hd (dvd_refl _)⟩

end BoundaryDomains.Controller
