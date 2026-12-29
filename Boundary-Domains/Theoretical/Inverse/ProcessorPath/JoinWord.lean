import Theoretical.Inverse.ProcessorPath.PathBox
import Theoretical.Inverse.ProcessorPath.PathStep
import Theoretical.Inverse.Timetable.FiniteInputs
import Theoretical.Inverse.CounterPath.WindowControl

/-! # Splicing segments without any transition across a payment boundary -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [DecidableEq K] {T : ℕ → ℕ}
  {C : Machine Q K} {a : Q × Bool → Op V} {g : ℕ → Core → Square d}

theorem Dated.path (hh : Dated (schedule C a) T)
    (h : ∀ i < n, Realizes F (schedule C a) (start T i) (duration T i) s r (u i) (g i))
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Path F C (decoder a) none (stream T u) n s r (exhibitAt (schedule C a) T g) := by
  have inside (i j : ℕ) (hj : j ≤ duration T i) (ht : start T i+j < n) : i < n := by
    rw [← epoch_inside hh.inc hj]
    exact (epoch_le hh.inc _).trans_lt ht
  have pay (t : ℕ) (ht : t<n) :
      IsProjection (exhibitAt (schedule C a) T g t none) ∧
      stream T u t-r ≤ ((exhibitAt (schedule C a) T g t none).rank:ℝ)/d := by
    obtain ⟨i,j,rfl,hj,_⟩ := inside_segment hh.inc t
    rw [exhibit_eq hh.inc _ _ hj]
    exact (h i (inside _ _ hj ht)).paid hh hr hj
  refine ⟨?_,?_,fun t ht => (pay t ht).1,fun t ht => (pay t ht).2⟩
  · intro t ht w
    obtain ⟨i,j,rfl,hj,_⟩ := inside_segment hh.inc t
    rw [exhibit_eq hh.inc _ _ hj]
    exact (h i (inside _ _ hj ht)).bus_boxes (hh.segment i) hj w
  · intro t ht w
    obtain ⟨i,j,rfl,hj,_⟩ := inside_segment hh.inc t
    rw [exhibit_eq hh.inc _ _ hj]
    refine (h i (inside _ _ hj (by omega))).local_step (hh.segment i) hs hj _ ?_ w
    intro hj'
    rw [Nat.add_assoc]
    exact exhibit_eq hh.inc _ _ hj'

end BoundaryDomains.Controller
