import Theoretical.Inverse.FactorNorm.LeftRegularAlgebra

/-! # Faithfulness makes the cone of sums of squares proper -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

def squareCone (R : Type) [Ring R] [StarRing R] : AddSubmonoid R :=
  AddSubmonoid.closure (Set.range fun s : R => star s * s)

theorem FiniteFactor.cone_trace (F : FiniteFactor τ) {A : R} (h : A ∈ squareCone R) :
    0 ≤ (τ A).re ∧ ((τ A).re = 0 → A = 0) := by
  unfold squareCone at h
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    refine ⟨F.nonneg y,fun hy => ?_⟩
    simp only [(F.faithful y).mp hy,mul_zero]
  | zero =>
    have h0 := F.normalized 0
    rw [map_zero] at h0
    simp [h0]
  | add x y _ _ hx hy =>
    rw [F.additive,Complex.add_re]
    refine ⟨add_nonneg hx.1 hy.1,fun h => ?_⟩
    rw [hx.2 (by linarith [hx.1,hy.1]),hy.2 (by linarith [hx.1,hy.1]),zero_add]

theorem FiniteFactor.cone_cancel (F : FiniteFactor τ) {A B : R} (hA : A ∈ squareCone R)
    (hB : B ∈ squareCone R) (h : A+B = 0) : A = 0 := by
  have h0 := F.normalized 0
  rw [map_zero,← h,F.additive] at h0
  have ht := congrArg Complex.re h0
  rw [Complex.add_re,Complex.zero_re] at ht
  apply (F.cone_trace hA).2
  linarith [(F.cone_trace hA).1,(F.cone_trace hB).1]

abbrev FiniteFactor.actionOrder (F : FiniteFactor τ) : PartialOrder R where
  le A B := ∃ P, P ∈ squareCone R ∧ B = A + P
  le_refl A := ⟨0,(squareCone R).zero_mem,(add_zero A).symm⟩
  le_trans A B C := by
    rintro ⟨P,hp,rfl⟩ ⟨Q,hq,rfl⟩
    exact ⟨P+Q,(squareCone R).add_mem hp hq,add_assoc A P Q⟩
  le_antisymm A B := by
    rintro ⟨P,hp,rfl⟩ ⟨Q,hq,h⟩
    have hz : P+Q = 0 := add_left_cancel (a := A) (by rw [← add_assoc,← h,add_zero])
    rw [F.cone_cancel hp hq hz,add_zero]

theorem FiniteFactor.actionStarOrdered (F : FiniteFactor τ) :
    letI := F.actionOrder
    StarOrderedRing R := by
  let inst := F.actionOrder
  exact ⟨fun _ _ => Iff.rfl⟩

end BoundaryDomains.Tracial
