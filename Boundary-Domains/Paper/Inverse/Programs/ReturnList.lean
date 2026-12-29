import Statement.Inverse.Programs.ReturnData
import Paper.Inverse.Programs.CostEndpoints
import Paper.Foundations.Costs.UnitaryCost

/-! # Exact evaluation of the graph list, including its limiting cost -/

noncomputable section
namespace BoundaryDomains.Program

open scoped Classical
variable {V W : Type*} {d : ℕ} {F : Coeff} {z K Q ρ : ℝ}

theorem eval_minus (X : Table V d) (f g : Expr V) :
    eval X (f.minus g) = eval X f - eval X g := by
  simp [Expr.minus,eval,sub_eq_add_neg]

theorem eval_vertex (X : Table V d) (v : V) :
    eval X (vertexTest v) = Residual.half (X v) := by
  simp [vertexTest,eval,eval_minus,Residual.half]

theorem eval_factor (X : Table V d) (v : V) :
    eval X (edgeFactor v) = Residual.corrected (X v) := by
  simp only [edgeFactor,eval_minus,eval,eval_vertex,Residual.corrected,Rat.cast_one,one_smul]

variable [Fintype V]

theorem return_numerator (E : V → V → Prop) (X : Table V d) (z : ℝ) :
    numerator (returnList E) z X = Residual.loss E false z X := by
  let f (e : V × V) := badCount
    (Residual.corrected (X e.2) * Residual.corrected (X e.1)) z
  have h : ∑ e : {e : V × V // E e.2 e.1}, f e.val =
      ∑ v, ∑ u, if E u v then f (v,u) else 0 := by
    have hh := Finset.sum_subtype (F:=inferInstance) (p:=fun e : V × V => E e.2 e.1)
      (Finset.univ.filter fun e => E e.2 e.1) (by simp) f
    rw [← hh,Finset.sum_filter,Fintype.sum_prod_type]
  rw [numerator,Fintype.sum_sum_type,Residual.loss]
  simp only [returnList,eval_vertex,eval,eval_factor]
  exact congrArg (fun a => (∑ v, badCount (Residual.half (X v)) z) + a) h

theorem return_isLeast (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) :
    IsLeast (Residual.prices F E false d z) (price F (returnList E) d z) := by
  constructor
  · obtain ⟨X,hx,he⟩ := price_attained F (returnList E) d z
    rw [return_numerator] at he
    exact ⟨X,fun v => (hx v).1,fun v => (hx v).2,he⟩
  · rintro _ ⟨X,hu,hf,rfl⟩
    rw [← return_numerator]
    exact price_le _ _ fun v => ⟨hu v,hf v⟩

theorem return_price (E : V → V → Prop) (hd : 0 < d) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    price .complex (returnList E) d z = (Fintype.card V:ℝ) - optimum .complex E d z := by
  exact (return_isLeast _ _ _ _).unique (Residual.same_threshold E hd hz hu)

theorem return_strict (F : Coeff) (E : V → V → Prop) (hd : 0 < d) :
    price F (returnList E) d 0 = (Fintype.card V:ℝ) - optimum F E d 0 := by
  exact (return_isLeast _ _ _ _).unique (Residual.strict_program F E false hd)

theorem return_endpoints (E : V → V → Prop) :
    best .complex (returnList E) 0 = (Fintype.card V:ℝ) - strict .complex E ∧
    limiting .complex (returnList E) = (Fintype.card V:ℝ) - soft .complex E := by
  have h (d : ℕ) (hd : 0 < d) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
      price .complex (returnList E) d (1*z) ≤
          (Fintype.card V:ℝ) - optimum .complex E (1*d) z ∧
        (Fintype.card V:ℝ) - optimum .complex E (1*d) z ≤
          price .complex (returnList E) d (z/1) := by
    simp [return_price E hd hz hu]
  obtain ⟨_,hs,hl,_⟩ := cost_endpoints one_pos one_pos (by norm_num) h
  exact ⟨hs.symm,hl.symm⟩

theorem same_gap (E : V → V → Prop) [Fintype W] (H : W → W → Prop)
    (hK : 0 < K) (hρ : 0 < ρ)
    (bounds : ∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ ρ →
      price .complex (returnList E) d (K*z) ≤ Q - optimum .complex H (11*d) z ∧
      Q - optimum .complex H (11*d) z ≤ price .complex (returnList E) d (z/K)) :
    (∀ d, 0 < d → optimum .complex H (11*d) 0 =
      Q - Fintype.card V + optimum .complex E d 0) ∧
    strict .complex H = Q - Fintype.card V + strict .complex E ∧
    soft .complex H = Q - Fintype.card V + soft .complex E ∧
    soft .complex H - strict .complex H = soft .complex E - strict .complex E := by
  obtain ⟨he,hs,hl,hg⟩ := cost_endpoints (by decide : 0 < (11:ℕ)) hK hρ bounds
  obtain ⟨h₁,h₂⟩ := return_endpoints E
  rw [h₁] at hs
  rw [h₂] at hl
  rw [h₁,h₂] at hg
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  intro d hd
  have h := he d hd
  rw [return_strict _ E hd] at h
  linarith

end BoundaryDomains.Program
