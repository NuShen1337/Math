import Paper.Bounds.OneTarget.JointPrice

/-! # Both infima vanish while every finite trace is positive -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] {G : V → V → Prop} {F : Coeff}
  {b k n t p d : ℕ} {u v x : ℝ}


theorem zero_bill (siegel : Factor.SiegelFourSquares) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧ 0 < Q ∧
      (∀ F, soft F A.Adj = Q) ∧
      ∀ p : ℕ, p.Prime → ∀ F : Coeff, Nonempty (Schedule F A.Adj p) ∧
        ∀ S : Schedule F A.Adj p,
          sInf (traceSet F A.Adj 1 Q (S.pad 1 Q) (S.length 1 Q) p) = 0 ∧
          sInf (amounts F A.Adj 1 Q (S.pad 1 Q) (S.length 1 Q) p (S.rate 1 Q) adjusted) = 0 ∧
          0 ∉ traceSet F A.Adj 1 Q (S.pad 1 Q) (S.length 1 Q) p := by
  obtain ⟨Y,f,A,Q,hc,hr,hg,hk,hs,hb,hm⟩ := joint_spread siegel r
    (u := 0) le_rfl (isAlgebraic_zero) (v := 0) le_rfl (isAlgebraic_zero)
  refine ⟨Y,f,A,Q,hc,hr,hg,hk,hs,?_⟩
  intro p hp F
  refine ⟨schedule_exists F A.Adj p,?_⟩
  intro S
  have he : (sInf (traceSet F A.Adj 1 Q (S.pad 1 Q) (S.length 1 Q) p),
      (Q:ℝ) * (S.length 1 Q + 2 : ℝ) *
        sInf (amounts F A.Adj 1 Q (S.pad 1 Q) (S.length 1 Q) p (S.rate 1 Q) adjusted)) ∈
        endpointBill F A.Adj Q p := ⟨S,rfl⟩
  have hz : endpointLoss F 0 0 = 0 := by cases F <;> simp [endpointLoss]
  rw [hb p hp F,hz,Set.mem_singleton_iff,Prod.mk.injEq] at he
  refine ⟨he.1,(mul_eq_zero.mp he.2).resolve_left (by positivity),?_⟩
  rintro ⟨d,P,hP,he⟩
  exact (hm p _ _ d P F (S.setup 1 Q Nat.one_pos hk) hP).ne he

end BoundaryDomains.Bounds.Capacity
