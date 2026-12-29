import Mathlib.Combinatorics.SimpleGraph.Basic
import Statement.Foundations.Experiments.GameData
import Theoretical.Foundations.Tables.Optimality

/-! # Charging each unordered edge once leaves the operator tests unchanged -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} {G : SimpleGraph V} {E : V → V → Prop} {d : ℕ}

theorem choose_orientation [Fintype V] (G : SimpleGraph V) :
    ∃ E : V → V → Prop, (∀ x y, G.Adj x y ↔ E x y ∨ E y x) ∧
      ∀ x y, E x y → ¬ E y x := by
  let f := Fintype.equivFin V
  refine ⟨fun x y => G.Adj x y ∧ f x < f y,fun x y => ?_,?_⟩
  · constructor
    · intro h
      rcases lt_or_gt_of_ne (f.injective.ne h.ne) with h'|h'
      · exact .inl ⟨h,h'⟩
      · exact .inr ⟨h.symm,h'⟩
    · exact fun h => h.elim (fun hx => hx.1) (fun hy => hy.1.symm)
  · exact fun _ _ h h' => h.2.not_ge h'.2.le

theorem same_fits (he : ∀ x y, G.Adj x y ↔ E x y ∨ E y x)
    (F : Coeff) (z : ℝ) (P : Table V d) : Fits F E z P ↔ Fits F G.Adj z P := by
  constructor
  · intro h
    refine ⟨h.proj,h.coeff,fun x y hxy => ?_⟩
    rcases (he x y).mp hxy with hu|hv
    · exact h.edge _ _ hu
    · rw [← l2_opNorm_conjTranspose,conjTranspose_mul,
        (h.proj _).hermitian,(h.proj _).hermitian]
      exact h.edge _ _ hv
  · intro h
    exact ⟨h.proj,h.coeff,fun x y hxy => h.edge _ _ ((he x y).mpr (.inl hxy))⟩

theorem same_envelope [Fintype V] (he : ∀ x y, G.Adj x y ↔ E x y ∨ E y x) (F : Coeff) :
    envelope F E = envelope F G.Adj := by
  funext z
  simp only [envelope,spectrum,scores,same_fits he]

theorem double_edges [Fintype V] (he : ∀ x y, G.Adj x y ↔ E x y ∨ E y x)
    (ha : ∀ x y, E x y → ¬ E y x) (P : Table V d) :
    traceError G.Adj P = 2 * traceError E P := by
  let f (u v : V) := if E u v then (P u * P v).trace.re else 0
  have h (u v : V) :
      (if G.Adj u v then (P u * P v).trace.re else 0) = f u v + f v u := by
    rw [he]
    by_cases huv : E u v
    · simp only [f,huv,ha u v huv,true_or,↓reduceIte,add_zero]
    · simp only [f,huv,false_or,↓reduceIte,zero_add]
      rw [Matrix.trace_mul_comm]
  unfold traceError
  simp_rw [h,Finset.sum_add_distrib]
  rw [two_mul,← add_div]
  congr 2
  exact Finset.sum_comm

end BoundaryDomains.Pricing
