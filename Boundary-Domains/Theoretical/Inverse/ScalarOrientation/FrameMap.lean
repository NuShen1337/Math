import Theoretical.Inverse.ScalarOrientation.NormalizedFrame

/-! # Multiplication and scalar action after compression by a commuting corner -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

theorem FrameChoice.read_one (F : FrameChoice D) : F.read 1 = 1 := by
  funext i
  simp only [FrameChoice.read,Pi.one_apply,Matrix.mul_one,F.iso]

theorem FrameChoice.read_add (F : FrameChoice D) (A B : D.Rows) :
    F.read (A+B) = F.read A + F.read B := by
  funext i
  simp only [FrameChoice.read,Pi.add_apply,Matrix.mul_add,Matrix.add_mul]

theorem FrameChoice.read_star (F : FrameChoice D) (A : D.Rows) :
    F.read (star A) = star (F.read A) := by
  funext i
  change (F.basis i)ᴴ * (A i)ᴴ * F.basis i = ((F.basis i)ᴴ * A i * F.basis i)ᴴ
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem FrameChoice.read_project (F : FrameChoice D) (A : D.Rows) :
    F.read (A*F.projection) = F.read A := by
  funext i
  simp only [FrameChoice.read,FrameChoice.projection,Pi.mul_apply,Matrix.mul_assoc,F.iso,
    Matrix.mul_one]

theorem FrameChoice.read_mul (F : FrameChoice D) (A B : D.Rows)
    (hc : Commute (D.reduce F.projection) (D.reduce B)) :
    F.target.reduce (F.read (A*B)) =
      F.target.reduce (F.read A) * F.target.reduce (F.read B) := by
  have he : F.read A * F.read B = F.read (A*(F.projection*B)) := by
    funext i
    simp only [FrameChoice.read,FrameChoice.projection,Pi.mul_apply,Matrix.mul_assoc]
  rw [← map_mul,he,← F.read_project (A*B)]
  apply F.read_eq
  rw [map_mul,map_mul,map_mul,map_mul,mul_assoc,hc.eq]

theorem FrameChoice.read_scalar (F : FrameChoice D) (A : D.Rows) (z : ℂ)
    (h : D.reduce A * D.reduce F.projection = z • D.reduce F.projection) :
    F.target.reduce (F.read A) = algebraMap ℂ F.target.Space z := by
  have he : F.read (algebraMap ℂ D.Rows z) = algebraMap ℂ F.target.Rows z := by
    funext i
    change (F.basis i)ᴴ * algebraMap ℂ (Square (D.ord i)) z * F.basis i =
      algebraMap ℂ (Square (F.size i)) z
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,F.iso]
  have hs : D.reduce (A*F.projection) = D.reduce (algebraMap ℂ D.Rows z * F.projection) := by
    rw [map_mul,map_mul,h,Algebra.smul_def]
    rfl
  have hv := F.read_eq hs
  rw [F.read_project,F.read_project,he] at hv
  exact hv

end BoundaryDomains.RankRing
