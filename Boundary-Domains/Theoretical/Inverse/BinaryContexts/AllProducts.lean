import Statement.Inverse.BinaryContexts.SignModel
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Foundations.Reader.CliqueRank

/-! # Products of any number of commuting orthogonal projections -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}

theorem product_projection (f : Fin n → Square d) (hp : ∀ i, IsProjection (f i))
    (hc : ∀ i j, f i * f j = f j * f i) : IsProjection (List.ofFn f).prod := by
  induction n with
  | zero => simpa using projection_one d
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    let L := List.ofFn fun i : Fin n => f i.succ
    have hh : IsProjection L.prod := ih _ (fun i => hp i.succ) fun i j => hc _ _
    have hm : Commute (f 0) L.prod := by
      apply Commute.list_prod_right
      intro X hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact hc _ _
    change IsProjection (f 0*L.prod)
    constructor
    · rw [conjTranspose_mul,hh.hermitian,(hp 0).hermitian]
      exact hm.symm.eq
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L.prod,hm.symm.eq,Matrix.mul_assoc (f 0),
      hh.idem,← Matrix.mul_assoc,(hp 0).idem]

theorem product_entries (f : Fin n → Square d) (hp : ∀ i, Entries F (f i)) :
    Entries F (List.ofFn f).prod := by
  induction n with
  | zero => simpa using (Entries.one (α:=Fin d) F)
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact (hp _).mul (ih _ fun i => hp i.succ)

theorem product_absorb (f : Fin n → Square d) (hp : ∀ i, IsProjection (f i))
    (hc : ∀ i j, f i * f j = f j * f i) (i : Fin n) :
    f i * (List.ofFn f).prod = (List.ofFn f).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← Matrix.mul_assoc,(hp 0).idem]
    rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc]
    exact congrArg (f 0 * ·) (ih _ (fun k => hp k.succ) (fun k l => hc _ _) j)

theorem product_fixed (f : Fin n → Square d) {A : Square d}
    (h : ∀ i, f i * A = A) : (List.ofFn f).prod*A=A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_assoc,ih _ (fun k => h k.succ),h]

end BoundaryDomains.Binary
