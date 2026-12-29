import Theoretical.Foundations.Tables.Amplification
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Superadditivity of the optimal unnormalized rank -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V : Type*} {E : V → V → Prop} {d m : ℕ} {F : Coeff} {z : ℝ}

theorem diagonalPair_proj {A : Square d} {B : Square m}
    (ha : IsProjection A) (hb : IsProjection B) :
    IsProjection (diagonalPair (A,B)) := by
  constructor
  · rw [← star_eq_conjTranspose, ← map_star]
    exact congrArg diagonalPair (Prod.ext ha.hermitian hb.hermitian)
  · rw [← map_mul]
    exact congrArg diagonalPair (Prod.ext ha.idem hb.idem)

theorem diagonalPair_rank {A : Square d} {B : Square m}
    (ha : IsProjection A) (hb : IsProjection B) :
    (diagonalPair (A,B)).rank = A.rank + B.rank := by
  have h := (diagonalPair_proj ha hb).trace_eq_rank
  change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)).trace = _ at h
  have he : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [reindex_trace, he, ha.trace_eq_rank, hb.trace_eq_rank] at h
  exact_mod_cast h.symm

theorem Fits.directSum {P : Table V d} {Q : Table V m}
    (hp : Fits F E z P) (hq : Fits F E z Q) :
    Fits F E z (fun v => diagonalPair (P v,Q v)) := by
  constructor
  · intro v
    exact diagonalPair_proj (hp.proj v) (hq.proj v)
  · intro v i j
    change F.admits (fromBlocks (P v) 0 0 (Q v)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    rcases finSumFinEquiv.symm i with i|i <;> rcases finSumFinEquiv.symm j with j|j
    · exact hp.coeff v i j
    · exact F.zero
    · exact F.zero
    · exact hq.coeff v i j
  · intro u v e
    rw [← map_mul]
    apply (NonUnitalStarAlgHom.norm_apply_le diagonalPair _).trans
    rw [Prod.norm_def]
    exact max_le (hp.edge _ _ e) (hq.edge _ _ e)

variable [Fintype V]

theorem Fits.le_peakRank {P : Table V d} (h : Fits F E z P) :
    totalRank P ≤ peakRank F E z d := by
  have hb : BddAbove {r | ∃ Q : Table V d, Fits F E z Q ∧ totalRank Q = r} := by
    refine ⟨Fintype.card V * d,?_⟩
    rintro _ ⟨Q,_,rfl⟩
    exact totalRank_le Q
  exact le_csSup hb ⟨P,h,rfl⟩

theorem peakRank_attained (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    ∃ P : Table V d, Fits F E z P ∧ totalRank P = peakRank F E z d := by
  let R : Set ℕ := {r | ∃ Q : Table V d, Fits F E z Q ∧ totalRank Q = r}
  have hb : BddAbove R := by
    refine ⟨Fintype.card V * d,?_⟩
    rintro _ ⟨Q,_,rfl⟩
    exact totalRank_le Q
  exact Nat.sSup_mem (show R.Nonempty from ⟨_,_,fits_zero _ _ _ hz,rfl⟩) hb

theorem peakRank_superadditive (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) (d m : ℕ) :
    peakRank F E z d + peakRank F E z m ≤ peakRank F E z (d+m) := by
  obtain ⟨P,hp,h1⟩ := peakRank_attained F E d hz
  obtain ⟨Q,hq,h2⟩ := peakRank_attained F E m hz
  have h := (hp.directSum hq).le_peakRank
  rw [← h1, ← h2]
  simpa only [totalRank, fun v => diagonalPair_rank (hp.proj v) (hq.proj v),
    Finset.sum_add_distrib] using h

theorem optimum_eq_peakRank (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    optimum F E d z = (peakRank F E z d : ℝ) / d := by
  obtain ⟨P,hp,hP⟩ := peakRank_attained F E d hz
  obtain ⟨Q,hq,hQ⟩ := optimum_attained F E d hz
  apply le_antisymm
  · rw [← hQ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hq.le_peakRank) (Nat.cast_nonneg _)
  · rw [← hP]
    exact hp.le_optimum

end BoundaryDomains
