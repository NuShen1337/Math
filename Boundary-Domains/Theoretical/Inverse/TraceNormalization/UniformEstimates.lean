import Statement.Inverse.TraceNormalization.UniformRows
import Theoretical.Foundations.Corners.CornerRead

/-! # Uniform bounds are stable under the star-ring operations -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows}

theorem Tower.controlled.zero (D : Tower) : D.controlled 0 :=
  ⟨0,fun i => by simp⟩

theorem Tower.controlled.add (ha : D.controlled A) (hb : D.controlled B) :
    D.controlled (A+B) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b,fun i => (norm_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

theorem Tower.controlled.sub (ha : D.controlled A) (hb : D.controlled B) :
    D.controlled (A-B) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b,fun i => (norm_sub_le _ _).trans (add_le_add (ha i) (hb i))⟩

theorem Tower.controlled.mul (ha : D.controlled A) (hb : D.controlled B) :
    D.controlled (A*B) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a*b,fun i => (norm_mul_le _ _).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))⟩

theorem Tower.controlled.adj (ha : D.controlled A) : D.controlled (star A) := by
  obtain ⟨a,ha⟩ := ha
  exact ⟨a,fun i => by rw [Pi.star_apply,norm_star]; exact ha i⟩

theorem Tower.controlled.scale (ha : D.controlled A) (z : ℂ) : D.controlled (z • A) := by
  obtain ⟨a,ha⟩ := ha
  refine ⟨‖z‖ * a,fun i => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)

theorem Tower.controlled.of_unitary (h : ∀ i, A i ∈ unitary (Square (D.ord i))) :
    D.controlled A :=
  ⟨1,fun i => frame_contraction (h i).1⟩

theorem Tower.controlled.scalar (D : Tower) (z : ℂ) :
    D.controlled (algebraMap ℂ D.Rows z) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Tower.controlled.of_unitary (D := D) (A := 1) (fun _ => one_mem _)).scale z

end BoundaryDomains.RankRing
