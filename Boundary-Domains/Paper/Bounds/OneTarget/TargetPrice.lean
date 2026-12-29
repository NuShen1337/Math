import Paper.Bounds.OneTarget.KernelWitness
import Paper.Bounds.EdgeValue.CapacityPrice
import Statement.Bounds.OneTarget.AtLimit

/-! # Exact field dependence and logarithmic cost at the limiting target -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] {G : V → V → Prop} {F : Coeff}
  {b k n t p d : ℕ} {u v x : ℝ}


theorem at_limit [Nonempty V] (hk : 0 < k) (ha : soft .complex G = (k:ℝ))
    (F : Coeff) (hp : p.Prime) :
    endpointBill F G k p = {(0,(k:ℝ)-strict F G)} := by
  have hj : strict F G ≤ (k:ℝ) :=
    (strict_le_complex F G).trans ((strict_le_soft _ _).trans ha.le)
  have he (S : Schedule F G p) :
      (sInf (traceSet F G 1 k (S.pad 1 k) (S.length 1 k) p),
        (k:ℝ) * (S.length 1 k + 2 : ℝ) *
          sInf (amounts F G 1 k (S.pad 1 k) (S.length 1 k) p (S.rate 1 k) adjusted)) =
        (0,(k:ℝ)-strict F G) := by
    apply Prod.ext
    · exact ((S.included_iff hp Nat.one_pos hk).mpr (by simp [ha])).2.2
    · simpa [max_eq_right (sub_nonneg.mpr hj)] using S.term hp Nat.one_pos hk
  obtain ⟨S⟩ := schedule_exists F G p
  ext x
  rw [Set.mem_singleton_iff]
  exact ⟨fun ⟨T,ht⟩ => ht.symm.trans (he T),fun e => ⟨S,(he S).trans e.symm⟩⟩

theorem target_growth (hk : 0 < k) (hp : p.Prime)
    (h : endpointBill F G k p = {(0,x)}) (S : Schedule F G p)
    {T : Table (Board G 1 k (S.pad 1 k)) d}
    (hv : Valid F G 1 k (S.pad 1 k) (S.length 1 k) p T)
    (hm : 0 < mass (reading G 1 k (S.pad 1 k) (S.length 1 k) T))
    (hc : mass (reading G 1 k (S.pad 1 k) (S.length 1 k) T) <
      x / ((k:ℝ) * (S.length 1 k + 2 : ℝ))) :
    x / ((k:ℝ) * (S.length 1 k + 2 : ℝ)) *
      Real.log (x / ((k:ℝ) * (S.length 1 k + 2 : ℝ)) /
        mass (reading G 1 k (S.pad 1 k) (S.length 1 k) T)) ≤ S.rate 1 k d T := by
  have hs := S.setup 1 k Nat.one_pos hk
  have hr := S.priced 1 k Nat.one_pos hk
  have hm' : (sInf (traceSet F G 1 k (S.pad 1 k) (S.length 1 k) p),
        (k:ℝ) * (S.length 1 k + 2 : ℝ) *
          sInf (amounts F G 1 k (S.pad 1 k) (S.length 1 k) p (S.rate 1 k) adjusted)) ∈
        endpointBill F G k p := ⟨S,rfl⟩
  rw [h,Set.mem_singleton_iff,(price_comparison hs Nat.one_pos hk hp hr).1] at hm'
  have he : x / ((k:ℝ) * (S.length 1 k + 2 : ℝ)) = benchmark F G 1 k (S.length 1 k) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [mul_comm]
    exact (congrArg Prod.snd hm').symm
  rw [he] at hc ⊢
  exact fee_growth hs Nat.one_pos hk hp hr hv hm hc

end BoundaryDomains.Bounds.Capacity
