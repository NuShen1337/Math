import Paper.Inverse.AmplifiedCorners.AmplifiedLimits

/-! # A trace preserving map from a fixed amplification to larger matrix orders -/

noncomputable section
namespace BoundaryDomains.Tracial.Blocks

open Matrix Finset Filter Topology Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k n : ℕ}

theorem representatives {w : Ultrafilter ℕ}
    (X : Matrix (Fin k) (Fin k) (Product w)) :
    ∃ Y : Panel k, (quotient w).toRingHom.mapMatrix Y = X := by
  choose A hA using fun i j => quotient_onto (w : Filter ℕ) (X i j)
  exact ⟨Matrix.of A,Matrix.ext fun i j => hA i j⟩

theorem entrywise_star (w : Ultrafilter ℕ) (X : Panel k) :
    (quotient w).toRingHom.mapMatrix (star X) = star ((quotient w).toRingHom.mapMatrix X) := by
  ext i j
  exact (quotient_star (ω := (w : Filter ℕ)) (X j i)).symm

theorem image_map (hk : 0 < k) {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop) :
    ∃ v : Ultrafilter ℕ, (v : Filter ℕ) ≤ atTop ∧
      ∃ f : Matrix (Fin k) (Fin k) (Product w) → Product v,
        f 0 = 0 ∧ (∀ X Y, f (X * Y) = f X * f Y) ∧
        (∀ X, f (star X) = star (f X)) ∧
        ∀ X, tau v (f X) = matrixTrace (tau w) (Fin k) X := by
  let v := w.map (fun n => k*n)
  choose X hX using fun x : Matrix (Fin k) (Fin k) (Product w) => representatives x
  choose A hA using fun x => lift_blocks hk (X x)
  refine ⟨v,larger_orders hk hw,fun x => quotient v (A x),?_,?_,?_,?_⟩
  · rw [← map_zero (quotient v)]
    refine same_blocks hk hw (hA 0) (X := X 0) (Y := 0) (fun n => ?_) ?_
    · rw [map_zero]
      rfl
    · rw [hX,map_zero]
  · intro x y
    rw [← map_mul]
    refine same_blocks hk hw (hA (x*y)) (Y := X x * X y) (fun n => ?_) ?_
    · change (A x).val (k*n) * (A y).val (k*n) = _
      rw [hA,hA,map_mul]
    · rw [map_mul,hX,hX,hX]
  · intro x
    rw [quotient_star]
    refine same_blocks hk hw (hA (star x)) (Y := star (X x)) (fun n => ?_) ?_
    · change star ((A x).val (k*n)) = _
      rw [hA,atSize_star]
    · rw [entrywise_star,hX,hX]
  · intro x
    exact (trace_blocks w (hA x)).trans (congrArg _ (hX x))

end BoundaryDomains.Tracial.Blocks
