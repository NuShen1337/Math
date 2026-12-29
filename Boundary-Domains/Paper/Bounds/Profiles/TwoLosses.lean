import Paper.Bounds.Profiles.LossMixture
import Paper.Foundations.Resources.Limits

/-! # The extremal readings on a single compact region -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

theorem soft_member (E : V → V → Prop) :
    ∃ b, (soft .complex E,b) ∈ region E := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hw (j : ℕ) : ∃ (d : ℕ) (_ : 0 < d) (P : Table V d), Fits .complex E (u j) P ∧
      soft .complex E - u j ≤ score P := by
    obtain ⟨d,hd,P,hp,hs⟩ := below_soft (hu j) (sub_lt_self (soft .complex E) (hu j))
    exact ⟨d,hd,P,hp,hs⟩
  choose a ha Y hp hs using hw
  have he : Tendsto (fun j => score (Y j)) atTop (𝓝 (soft .complex E)) := by
    have hl := ht.const_sub (soft .complex E)
    rw [sub_zero] at hl
    have hr : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl
      ((envelope_tendsto .complex E).comp hr) hs fun j => (hp j).le_envelope (ha j)
  have hi : Tendsto (fun j => traceError E (Y j)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun j => fee .total E * u j^2) atTop (𝓝 0) := by
      simpa using (ht.pow 2).const_mul (fee .total E)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
      (fun j => traceError_nonneg _ (hp j).proj) fun j => ?_
    rw [← total_error]
    exact operator_bound .total (ha j) (hp j)
  obtain ⟨b,_,φ,hφ,hb⟩ := isCompact_Icc.tendsto_subseq
    (fun n => price_bounds E (Y n) (ha n))
  exact ⟨b,region_iff.mpr ⟨fun n => a (φ n),fun n => Y (φ n),fun n => ha _,
    fun n => (hp _).proj,he.comp hφ.tendsto_atTop,hb,hi.comp hφ.tendsto_atTop⟩⟩

theorem strict_member (E : V → V → Prop) : (strict .complex E,0) ∈ region E := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hw (j : ℕ) : ∃ (d : ℕ) (_ : 0 < d) (P : Table V d), Fits .complex E 0 P ∧
      strict .complex E - u j ≤ score P := by
    obtain ⟨d,hd,P,hp,hs⟩ := witness_below_envelope le_rfl
      (sub_lt_self (envelope .complex E 0) (hu j))
    exact ⟨d,hd,P,hp,hs⟩
  choose a ha Y hp hs using hw
  have hl := ht.const_sub (strict .complex E)
  rw [sub_zero] at hl
  have he : ∀ n, traceError E (Y n) = 0 := by
    intro n
    have h := operator_bound .total (ha n) (hp n)
    rw [total_error,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact le_antisymm h (traceError_nonneg _ (hp n).proj)
  refine region_iff.mpr ⟨a,Y,ha,fun n => (hp n).proj,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hs
      (fun n => (hp n).le_envelope (ha n)),?_,?_⟩
  · exact tendsto_const_nhds.congr fun n => (zero_price (hp n)).symm
  · exact tendsto_const_nhds.congr fun n => (he n).symm

theorem region_theorem (E : V → V → Prop) :
    IsCompact (region E) ∧ Convex ℝ (region E) ∧
    IsGreatest (Prod.fst '' region E) (soft .complex E) := by
  obtain ⟨b,hb⟩ := soft_member E
  refine ⟨region_compact E,region_convex E,⟨_,hb,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (region_le hx).1

theorem two_losses (E : V → V → Prop) :
    IsGreatest (Prod.fst '' region E) (soft .complex E) ∧
    IsGreatest ((fun x => x.1-x.2) '' region E) (strict .complex E) ∧
    IsLeast ((fun x => soft .complex E - x.1 + x.2) '' region E) (gap E) := by
  refine ⟨(region_theorem E).2.2,⟨⟨_,strict_member E,sub_zero _⟩,?_⟩,
    ⟨_,strict_member E,add_zero _⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (region_le hx).2
  · rintro _ ⟨x,hx,rfl⟩
    change gap E ≤ soft .complex E - x.1 + x.2
    unfold gap
    linarith [(region_le hx).2]

theorem minimum_face (E : V → V → Prop) :
    IsLeast (face E) (topPrice E) ∧ gap E ≤ topPrice E := by
  have hc : IsClosed (face E) :=
    (region_closed E).preimage (show Continuous (fun b : ℝ => (soft .complex E,b)) by fun_prop)
  have hb : BddBelow (face E) := ⟨0,fun b h => (region_box (E:=E)
    (x:=(soft .complex E,b)) h).2.1⟩
  have h : topPrice E ∈ face E := hc.csInf_mem (soft_member E) hb
  refine ⟨⟨h,fun _ hm => csInf_le hb hm⟩,?_⟩
  have hi := (region_le (E:=E) (x:=(soft .complex E,topPrice E)) h).2
  exact sub_le_comm.mp hi

end BoundaryDomains.Bounds.Loss
