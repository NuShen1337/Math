import Theoretical.Foundations.FiniteDecision.SignalEval
import Theoretical.Foundations.FiniteDecision.SignalScalar
import Theoretical.Foundations.FiniteDecision.CommutingCharacter

/-! # A scalar solution in the joint spectrum -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Tracial RankRing

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {X : Option V → R}

theorem recover_assignment {q : J → Clause V} (h : FiniteFactor τ) (hu : ∀ i, X i ∈ unitary R)
    (he : ∀ j, ringValue (algebraMap ℂ _) X (presentation q j) = 0) :
    Solvable q := by
  obtain ⟨hc,_,hs⟩ := (read_all q X).mp he
  obtain ⟨S,χ,u,v,ht⟩ := factor_coordinates h hu hc
  let y i := affine (u (some i)) (v (some i))
  let x i := scalar (χ (u (some i))).re
  have hX (i : V) : S.val (y i) = affine (X (some i)) (star (X (some i))) := by
    unfold y
    rw [map_affine]
    change affine ((u (some i)):R) ((v (some i)):R) = _
    rw [(ht _).1,(ht _).2.1]
  have hχ (i : V) : χ (y i) = (x i : ℂ) := by
    unfold y
    rw [map_affine,(ht _).2.2.2]
    exact affine_scalar _
  refine ⟨x,fun i => scalar_range (ht (some i)).2.2.1,fun j => ?_⟩
  have hY : (q j).holds y := Clause.pull S.val.toRingHom Subtype.val_injective hX (hs j)
  have hZ : (q j).holds (fun i => (x i:ℂ)) := Clause.push χ.toRingHom hχ hY
  exact Clause.pull (algebraMap ℝ ℂ) Complex.ofReal_injective (fun _ => rfl) hZ

end BoundaryDomains.FiniteTest
