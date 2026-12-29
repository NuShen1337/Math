import Statement.Inverse.Cubic.ChainGraph
import Theoretical.Foundations.Corners.ResidualVertex
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # The exact loss of one two-edge step over the original field -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem column_rank (ha : IsProjection A) (h : ‖B*A‖ < 1) :
    ((1-B)*A).rank = A.rank := by
  have hu : IsUnit (1-B*A) := (Units.oneSub (B*A) h).isUnit
  have he : (1-B)*A = (1-B*A)*A := by rw [sub_mul,sub_mul,Matrix.mul_assoc,ha.idem]
  rw [he,rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu)]

theorem diff_rank (hp : IsProjection P) (hq : IsProjection Q) (he : P*Q = Q) :
    (P-Q).rank + Q.rank = P.rank := by
  have ht := (hp.diff hq he).trace_eq_rank
  rw [trace_sub,hp.trace_eq_rank,hq.trace_eq_rank] at ht
  have hh : ((P-Q).rank:ℂ) + Q.rank = P.rank := by rw [← ht,sub_add_cancel]
  exact_mod_cast hh

theorem missing_columns (ha : IsProjection A) (hb : IsProjection B)
    (hf : Entries F A) (hg : Entries F B) (h : ‖B*A‖ < 1) :
    ∃ R X : Square d, Entries F R ∧ Entries F X ∧ R.rank + A.rank + B.rank = d ∧
      (1-B)*A*X = (1-B)-R := by
  have hw := (Entries.one F).sub hg
  have hu := Residual.complement hb
  obtain ⟨D,X,hd,he,hx,_,hD,hr⟩ := Factor.range_matrix (hw.mul hf)
  have hh : (1-B)*D = D := by
    rw [← hD,← Matrix.mul_assoc,← Matrix.mul_assoc,hu.idem]
  refine ⟨(1-B)-D,X,hw.sub he,hx,?_,?_⟩
  · have he' : D.rank = A.rank := hr.trans (column_rank ha h)
    rw [← he',diff_rank hu hd hh,Nat.add_comm,Residual.complement_rank hb]
  · rw [hD,sub_sub_cancel]

theorem step_column (ha : IsProjection A) (hb : IsProjection B)
    (hf : Entries F A) (hg : Entries F B) (h : ‖B*A‖ < 1)
    (hp : IsProjection P) (hc : Entries F P) (ht : Entries F T) :
    ∃ Q U : Square d, IsProjection Q ∧ Entries F Q ∧ Entries F U ∧ P*Q = Q ∧ A*U = U ∧
      (1-B)*U = (1-B)*(T*Q) ∧ P.rank + A.rank + B.rank ≤ Q.rank+d := by
  obtain ⟨R,X,hr,hx,hb',he⟩ := missing_columns ha hb hf hg h
  obtain ⟨Q,hq,hq',hfix,hk,hl⟩ := field_trim hp hc (hr.mul ht)
  refine ⟨Q,A*X*(T*Q),hq,hq',(hf.mul hx).mul (ht.mul hq'),hfix,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc A A X,ha.idem]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc (1-B) A X,he,sub_mul,← Matrix.mul_assoc R,hk,sub_zero]
  · have hh := rank_mul_le_left R T
    omega

end BoundaryDomains.Cubic
