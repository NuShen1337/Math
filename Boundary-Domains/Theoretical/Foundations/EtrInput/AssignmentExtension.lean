import Statement.Foundations.EtrInput.FiniteVariables

/-! # Restriction and extension of assignments on the names used -/

noncomputable section
namespace BoundaryDomains.EtrInput

open FiniteTest hiding Test
open scoped Classical

theorem Arithmetic.eval_congr (p : Arithmetic) {x y : Bits → ℝ}
    (h : ∀ i ∈ p.names, x i = y i) : p.eval x = p.eval y := by
  induction p with
  | variableName i => exact h i (by simp [names])
  | rational _ => rfl
  | addition p q hp hq | product p q hp hq =>
    have ha := hp (fun i hi => h i (Finset.mem_union_left _ hi))
    have hb := hq (fun i hi => h i (Finset.mem_union_right _ hi))
    simp only [eval,ha,hb]

theorem finiteEquality_iff (p q : Arithmetic) :
    finiteEquality p q ↔ ∃ v : Bits → ℝ, p.eval v = q.eval v := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,hx⟩
  · rintro ⟨v,hv⟩
    let S := p.names ∪ q.names
    let x : ↥S → ℝ := fun i => v i
    have he (i) (hi : i ∈ S) : assign S 0 x i = v i := by simp [assign,hi,x]
    exact ⟨x,(p.eval_congr (fun i h => he i (Finset.mem_union_left _ h))).trans
      (hv.trans (q.eval_congr (fun i h => he i (Finset.mem_union_right _ h))).symm)⟩

theorem finiteRoot_iff (p : Arithmetic) : finiteRoot p ↔ root p := by
  simp [finiteRoot,finiteEquality_iff,Arithmetic.eval,root]

theorem row_congr {p : Rows} {c : Row} (hc : c ∈ p) {x y : Bits → ℝ}
    (h : ∀ i ∈ rowNames p, x i = y i) : c.holds x ↔ c.holds y := by
  have ht (i) (hi : i ∈ [field c 0,field c 1,field c 2]) : x i = y i :=
    h i (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,hi⟩))
  have h₀ := ht (field c 0) (by simp)
  have h₁ := ht (field c 1) (by simp)
  have h₂ := ht (field c 2) (by simp)
  cases c <;> simp [field] at h₀ h₁ h₂ <;> simp_all [Clause.holds]

theorem finiteInversion_iff (p : Rows) : finiteInversion p ↔ satisfies p := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨assign (rowNames p) 1 x,fun i => ?_,he⟩
    unfold assign
    split
    · exact hx _
    · norm_num
  · rintro ⟨v,hv,he⟩
    refine ⟨fun i => v i,fun i => hv _,fun c hc => ?_⟩
    exact (row_congr hc (fun i hi => by simp [assign,hi])).mpr (he c hc)

end BoundaryDomains.EtrInput
