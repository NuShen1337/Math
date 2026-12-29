import Paper.Inverse.TracePacking.TraceVanishing

/-! # Products vanish in the quotient exactly when the lifted overlap tends to zero -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

variable {P : V → SeqMat}

theorem lifted_overlap (hp : ∀ i n, IsProjection ((P i).val n))
    (h : Packed E (fun i => quotient w (P i))) (i j : V) :
    Tendsto (fun n => (if E i j then ((P i).val n * (P j).val n).trace.re else 0) / n)
      (w : Filter ℕ) (𝓝 0) := by
  by_cases he : E i j
  · have hx := h.edge i j he
    rw [← map_mul,quotient_zero] at hx
    change Tendsto (fun n => hsSquare ((P i).val n * (P j).val n)) (w : Filter ℕ) (𝓝 0) at hx
    simpa only [he,↓reduceIte,hsSquare,trace_cross (hp i _) (hp j _)] using hx
  · simp only [he,↓reduceIte,zero_div]
    exact tendsto_const_nhds

theorem lifted_error [Fintype V] (hp : ∀ i n, IsProjection ((P i).val n))
    (h : Packed E (fun i => quotient w (P i))) :
    Tendsto (fun n => traceError E (fun i => (P i).val n)) (w : Filter ℕ) (𝓝 0) := by
  have ht := tendsto_finsetSum (univ : Finset V) (fun j _ =>
    tendsto_finsetSum (univ : Finset V) (fun i _ => lifted_overlap hp h i j))
  simpa only [traceError,sum_div,sum_const_zero] using ht

end BoundaryDomains.Free
