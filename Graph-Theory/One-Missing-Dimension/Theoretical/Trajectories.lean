import Theoretical.Outputs
import Statement.Fifteen

/-! Step recursion, the ideal sign space, and the kernel of each data constraint. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {X : Type}

namespace Formula
variable (f : Formula X) (U : X → Iso D) (L : Frame D E)

omit [FiniteDimensional ℂ D] in
theorem recurrence (k) : f.walk U k =
    (f.move U k).toLinearEquiv.toLinearMap *
      match f.prev k with
      | none => 1
      | some l => f.walk U l := by
  rw [walk]
  cases h : f.prev k <;> rfl

def record : D →ₗ[ℂ] E :=
  (L.J 0).toLinearMap + ∑ k, (L.J (f.dst k)).toLinearMap.comp (f.walk U k)

def signMap : D →ₗ[ℂ] E := ∑ k ∈ f.terms, pm (f.neg k) • (L.J (f.dst k)).toLinearMap
def signs := LinearMap.range (f.signMap L)
def records := (LinearMap.ker (f.residual U)).map (f.record U L)

theorem dst_ne (k) : f.dst k ≠ 0 := (lt_of_lt_of_le (by decide : (0 : Axis) < 3) (f.dst_hi k)).ne'

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem record_apply (x : D) :
    f.record U L x = L.J 0 x + ∑ k, L.J (f.dst k) (f.walk U k x) := by
  simp [record,LinearMap.sum_apply]

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem sign_apply (y : D) :
    f.signMap L y = ∑ k ∈ f.terms, pm (f.neg k) • L.J (f.dst k) y := by
  simp [signMap,LinearMap.sum_apply]

theorem sign_coord (y : D) {k} (hk : k ∈ f.terms) :
    L.coord (f.dst k) (f.signMap L y) = pm (f.neg k) • y := by
  rw [f.sign_apply,map_sum,Finset.sum_eq_single_of_mem k hk]
  · rw [map_smul,L.coord_J]
  · intro j _ hj
    rw [map_smul,L.coord_ne (f.dst_inj.ne hj.symm),smul_zero]

theorem sign_off (y : D) {i} (hi : i ∉ f.signSupport) : L.coord i (f.signMap L y) = 0 := by
  rw [f.sign_apply,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have he : i ≠ f.dst j := fun e => hi (Finset.mem_image.mpr ⟨j,hj,e.symm⟩)
  rw [map_smul,L.coord_ne he,smul_zero]

theorem signs_dim : finrank ℂ (f.signs L) = finrank ℂ D := by
  apply finrank_range_of_inj
  intro x y h
  have he := congrArg (L.coord (f.dst f.first)) h
  rw [f.sign_coord L _ f.mem, f.sign_coord L _ f.mem] at he
  cases hb : f.neg f.first <;> simpa [hb] using he

theorem polarity (k : Fin f.n) : pm (!(f.signBit k)) * pm (f.neg f.first) = pm (f.neg k) := by
  unfold signBit
  cases f.neg f.first <;> cases f.neg k <;> simp

theorem signs_of {z : E} (hs : ∀ i, i ∉ f.signSupport → L.coord i z = 0)
    (hp : ∀ k, k ∈ f.terms.erase f.first →
      L.coord (f.dst k) z = pm (!(f.signBit k)) • L.coord (f.dst f.first) z) :
    z ∈ f.signs L := by
  refine ⟨pm (f.neg f.first) • L.coord (f.dst f.first) z, L.ext ?_⟩
  intro i
  by_cases hi : i ∈ f.signSupport
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rw [f.sign_coord L _ hk, smul_smul]
    by_cases h : k = f.first
    · rw [h,pm_sq,one_smul]
    · have he := hp k (Finset.mem_erase.mpr ⟨h,hk⟩)
      rw [he]
      congr 1
      simp [signBit,pm_xor,mul_comm]
  · rw [f.sign_off L _ hi,hs _ hi]

@[simp] theorem start (x) : L.coord 0 (f.record U L x) = x := by
  rw [f.record_apply,map_add,L.coord_J,map_sum,Finset.sum_eq_zero,add_zero]
  exact fun k _ => L.coord_ne (f.dst_ne k).symm _

@[simp] theorem finish (x k) : L.coord (f.dst k) (f.record U L x) = f.walk U k x := by
  rw [f.record_apply,map_add,L.coord_ne (f.dst_ne k),zero_add,map_sum,
    Finset.sum_eq_single k]
  · rw [L.coord_J]
  · exact fun j _ hj => L.coord_ne (f.dst_inj.ne hj.symm) _
  · simp

theorem record_off (x) {a} (ha : a ∉ f.recordSupport) : L.coord a (f.record U L x) = 0 := by
  have ha0 : a ≠ 0 := fun e => ha (Finset.mem_insert.mpr (.inl e))
  rw [f.record_apply,map_add,L.coord_ne ha0,zero_add,map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  exact L.coord_ne (show a ≠ f.dst k from fun e =>
    ha (Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨k,hk,e.symm⟩)))) _

theorem step_record (x) (k) :
    L.coord (f.dst k) (f.record U L x) = f.move U k (L.coord (f.src k) (f.record U L x)) := by
  rw [f.finish, f.recurrence, Module.End.mul_apply]
  unfold src
  cases h : f.prev k <;> simp

theorem records_dim :
    finrank ℂ (f.records U L) + rk (f.residual U) = finrank ℂ D := by
  rw [records,dim_map_of_injective (Function.LeftInverse.injective (f.start U L)),add_comm]
  exact (f.residual U).finrank_range_add_finrank_ker

end Formula

namespace Formula
variable (f : Formula X) (U : X → Iso D) (L : Frame D E)

theorem unique_record {z : E} (hs : ∀ i, i ∉ f.recordSupport → L.coord i z = 0)
    (hp : ∀ k, L.coord (f.dst k) z = f.move U k (L.coord (f.src k) z)) :
    f.record U L (L.coord 0 z) = z := by
  have he (k) : L.coord (f.dst k) (f.record U L (L.coord 0 z)) = L.coord (f.dst k) z := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      rw [f.step_record,hp k]
      congr 1
      unfold src
      cases h : f.prev k with
      | none => exact f.start U L _
      | some l => exact ih l (f.before k l h)
  apply L.ext
  intro i
  by_cases hi : i ∈ f.recordSupport
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact f.start U L _
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    exact he _
  · rw [f.record_off U L _ hi,hs _ hi]

theorem inner_record (x y : D) :
    ⟪f.signMap L y,f.record U L x⟫_ℂ = ⟪y,f.residual U x⟫_ℂ := by
  rw [f.sign_apply,sum_inner,residual,LinearMap.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_left,L.inner,f.finish,LinearMap.smul_apply,inner_smul_right]
  cases f.neg k <;> simp

theorem kernel_iff (x : D) :
    f.record U L x ∈ (f.signs L)ᗮ ↔ x ∈ LinearMap.ker (f.residual U) := by
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right,← f.inner_record U L]
    exact h _ ⟨y,rfl⟩
  · rintro h _ ⟨y,rfl⟩
    rw [f.inner_record,h,inner_zero_right]

theorem into_records {z : E} (hs : ∀ i, i ∉ f.recordSupport → L.coord i z = 0)
    (hp : ∀ k, L.coord (f.dst k) z = f.move U k (L.coord (f.src k) z))
    (ht : z ∈ (f.signs L)ᗮ) : z ∈ f.records U L := by
  have he := f.unique_record U L hs hp
  exact ⟨_,(f.kernel_iff U L _).mp (he.symm ▸ ht),he⟩

end Formula

end Fifteen
end
