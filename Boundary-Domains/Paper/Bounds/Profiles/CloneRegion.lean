import Paper.Bounds.Profiles.CloneAverage

/-! # The whole region of a blow-up, including all suboptimal scores -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

theorem duplicate_limit (k : ℕ) (hx : (s,b) ∈ region E) :
    ((k:ℝ)*s,(k:ℝ)^2*b) ∈ region (copiesOf E k) := by
  have h : Set.MapsTo (dilation k) (finiteProfiles E) (finiteProfiles (copiesOf E k)) := by
    rintro _ ⟨d,hd,P,hp,rfl⟩
    exact ⟨d,hd,fun v => P v.1,fun v => hp v.1,duplicate_profile E k P⟩
  have hc := h.closure (show Continuous (dilation k) by unfold dilation; fun_prop)
    (x:=((s,b),0)) hx
  simpa only [region,Set.mem_ofPred_eq,dilation,mul_zero] using hc

variable [NeZero k]

theorem average_profile (he : ∀ v, ¬E v v) (Y : Table (V × Fin k) d) :
    (Fintype.card (V → Fin k) : ℝ)⁻¹ •
      ∑ f : V → Fin k, sample E (fun v => Y (v,f v)) =
      shrink k (sample (copiesOf E k) Y) := by
  have hc : (0:ℝ) < Fintype.card (V → Fin k) := Nat.cast_pos.mpr Fintype.card_pos
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  have h (a b c : ℝ) (ha : 0 < a) (e : a*b = (Fintype.card (V → Fin k):ℝ)*c) :
      (Fintype.card (V → Fin k):ℝ)⁻¹ * b = c/a := by
    rw [inv_mul_eq_div,div_eq_div_iff hc.ne' ha.ne',mul_comm b,e,mul_comm]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [Prod.smul_fst,Prod.fst_sum,smul_eq_mul,shrink,sample]
    exact h _ _ _ hk (choices_score Y)
  · simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sum,Prod.snd_sum,smul_eq_mul,shrink,sample]
    exact h _ _ _ (pow_pos hk 2) (choices_edges he
      (fun u v => ((Y u * Y v).rank:ℝ)/d))
  · simp only [Prod.smul_snd,Prod.snd_sum,smul_eq_mul,shrink,sample,← total_error]
    exact h _ _ _ (pow_pos hk 2) (choices_edges he
      (fun u v => (Y u * Y v).trace.re/d))

theorem shrink_finite (he : ∀ v, ¬E v v) :
    Set.MapsTo (shrink k) (finiteProfiles (copiesOf E k)) (closure (finiteProfiles E)) := by
  rintro _ ⟨d,hd,Y,hp,rfl⟩
  rw [← average_profile he Y,Finset.smul_sum]
  apply (convex_profiles E).sum_mem
  · exact fun _ _ => by positivity
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact fun f _ => subset_closure ⟨d,hd,_,fun v => hp (v,f v),rfl⟩

theorem shrink_limit (he : ∀ v, ¬E v v) (hx : (s,b) ∈ region (copiesOf E k)) :
    (s/k,b/(k:ℝ)^2) ∈ region E := by
  have hc := (shrink_finite (k:=k) he).closure
    (show Continuous (shrink k) by unfold shrink; fun_prop) (x:=((s,b),0)) hx
  simpa only [region,Set.mem_ofPred_eq,shrink,zero_div,closure_closure] using hc

theorem region_copies (he : ∀ v, ¬E v v) :
    region (copiesOf E k) =
      (fun x : ℝ × ℝ => ((k:ℝ)*x.1,(k:ℝ)^2*x.2)) '' region E := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  ext ⟨s,b⟩
  constructor
  · intro h
    exact ⟨_,shrink_limit he h,Prod.ext (mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0))
      (mul_div_cancel₀ _ (by positivity : (k:ℝ)^2 ≠ 0))⟩
  · rintro ⟨⟨u,v⟩,hx,heq⟩
    rw [← heq]
    exact duplicate_limit k hx

end BoundaryDomains.Bounds.Loss
