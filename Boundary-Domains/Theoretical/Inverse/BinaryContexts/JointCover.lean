import Theoretical.Inverse.BinaryContexts.AllProducts

/-! # Joint sign projections cover the whole space before removing forbidden outcomes -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}

theorem sum_products (f : Fin n → Bool → Square d) (h : ∀ i, f i false + f i true = 1) :
    ∑ a : Fin n → Bool, (List.ofFn fun i => f i (a i)).prod = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type]
    have he (b : Bool) :
        ∑ a : Fin n → Bool, (List.ofFn fun i => f i
          (Fin.cons (α:=fun _ : Fin (n+1) => Bool) b a i)).prod = f 0 b := by
      simp only [List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,← Matrix.mul_sum]
      rw [ih (fun i => f i.succ) (fun i => h i.succ),Matrix.mul_one]
    rw [Fintype.sum_bool]
    exact (congrArg₂ (·+·) (he true) (he false)).trans ((add_comm _ _).trans (h _))

theorem accepted_sum {D : Questions C V} (c : C) (X : Table V d)
    (hu : ∀ a, D.accepts c a = false → D.atom X c a = 0)
    (ht : ∀ i, spectral 1 (X (D.name c i)) false + spectral 1 (X (D.name c i)) true = 1) :
    ∑ a : D.Answers c, D.atom X c a.val = 1 := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun a => D.accepts c a = true)
    (D.atom X c)
  have h₀ : ∑ a : {a // ¬D.accepts c a = true}, D.atom X c a.val = 0 := by
    exact sum_eq_zero fun a _ => hu _ (by simpa using a.property)
  rw [h₀,add_zero] at he
  exact he.trans (sum_products (fun i => spectral 1 (X (D.name c i))) ht)

end BoundaryDomains.Binary
