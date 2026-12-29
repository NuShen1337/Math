import Theoretical.Inverse.CommonKernel.AxisCoordinates
import Theoretical.Inverse.MatrixDimension.MatrixRange
import Theoretical.Foundations.Costs.SupportBasis

/-! # Coordinates fixed by the main reference star -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem ref_route {i : Location L} (h : i ≠ anchor L) :
    src (ref i) = anchor L ∧ dst (ref i) = i := by
  rcases i with i|p
  · fin_cases i
    · exact (h rfl).elim
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

variable [Fintype J] {F : Location L → Square D} {M : Wire L → Square D}
  {δ : Scale (Square D)}

theorem axis_dimension (hδ : δ.tr = matrixTr D) (he : D = Fintype.card (Location L) * d)
    (hf : Balanced δ F) (i : Location L) : (F i).rank = d := by
  have h := hf.amount i
  rw [hδ,matrix_tr (hf.proj i)] at h
  have hp : 0 < D := by
    by_contra! hz
    have : D = 0 := Nat.eq_zero_of_le_zero hz
    simp [this] at h
  rw [← mul_div_assoc,(div_eq_iff (by positivity : (D:ℝ) ≠ 0)),one_mul,
    show (D:ℝ) = Fintype.card (Location L) * (d:ℝ) by exact_mod_cast he] at h
  have hn : 0 < (Fintype.card (Location L):ℝ) := by exact_mod_cast Fintype.card_pos
  exact_mod_cast mul_left_cancel₀ hn.ne' h

theorem coordinates_exists (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d) (hf : Balanced δ F)
    (hm : S.design.frame.Maps F M) :
    ∃ C : Columns L D d, C.axis = F ∧
      ∀ i, i ≠ anchor L → M (ref i) = C.transport (anchor L) i := by
  have hroot : ∃ A : Block ℂ D d, Aᴴ*A = 1 ∧ A*Aᴴ = F (anchor L) := by
    rw [← axis_dimension hδ he hf (anchor L)]
    exact (matrix_proj.mp (hf.proj _)).basis
  obtain ⟨A,ha,hb⟩ := hroot
  let Z (i : Location L) := if i = anchor L then A else M (ref i)*A
  have hz (i : Location L) :
      (Z i)ᴴ * Z i = 1 ∧ Z i * (Z i)ᴴ = F i ∧
        (i ≠ anchor L → M (ref i) = Z i * (Z (anchor L))ᴴ) := by
    by_cases h : i = anchor L
    · simp [h,Z,ha,hb]
    have hp := hm.move (ref i)
    rw [S.source,S.target,(ref_route h).1,(ref_route h).2] at hp
    simp only [Z,ite_eq_right h,ite_true,conjTranspose_mul]
    refine ⟨?_,?_,fun _ => ?_⟩
    · have hs : (M (ref i))ᴴ * M (ref i) = F (anchor L) := hp.left
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (M (ref i))ᴴ,hs,← hb,
        Matrix.mul_assoc A,ha,Matrix.mul_one,ha]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc (M (ref i)) A,hb,hp.src]
      exact hp.right
    · rw [Matrix.mul_assoc,hb,hp.src]
  have ho (i k : Location L) (h : i ≠ k) : (Z i)ᴴ * Z k = 0 := by
    have hu : F i * Z i = Z i := by rw [← (hz i).2.1,Matrix.mul_assoc,(hz i).1,Matrix.mul_one]
    have hv : F k * Z k = Z k := by rw [← (hz k).2.1,Matrix.mul_assoc,(hz k).1,Matrix.mul_one]
    rw [← hu,← hv,conjTranspose_mul,(matrix_proj.mp (hf.proj i)).hermitian,
      Matrix.mul_assoc,← Matrix.mul_assoc (F i),hf.disj i k h,Matrix.zero_mul,Matrix.mul_zero]
  have ht : ∑ i, Z i * (Z i)ᴴ = 1 := by simp_rw [fun i => (hz i).2.1]; exact hf.full
  let C : Columns L D d := ⟨Z,fun i => (hz i).1,ho,ht⟩
  refine ⟨C,funext fun i => (hz i).2.1,fun i hi => ?_⟩
  rw [Columns.transport,Columns.bridge,Matrix.mul_one]
  exact (hz i).2.2 hi

end BoundaryDomains.Common
