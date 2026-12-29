import Paper.Bounds.Weights.CopyGraph
import Paper.Bounds.Weights.CopyProjection

/-! # Reading the fixed test, including its isolated vertices -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

variable {G : Test (↥(labels w)) 2 21}

theorem rows_lower (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) (he : 0 ≤ ε)
    (ht : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (Y : Frames K m (fun _ : ↥(labels w) => r)) (hy : Ortho Y)
    (hi : ∀ u v, v ∈ G.adj u → u.val.1 = v.val.1 → (r:ℝ)*(1-ε) ≤ pair 1 (cross Y (u,v)))
    (ho : ∀ u v, v ∈ G.adj u → G.fixed u v = true → u.val.1 ≠ v.val.1 → cross Y (u,v) = 0) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d-B.trace)*(24*4000*20*ε)) ≤ m := by
  obtain ⟨hw₀,hws⟩ := symm_weights hb hw
  choose a ha using row_nonempty w
  let f (i : Fin k) (b : CopyIndex k) : ↥(labels w) :=
    if h : b ∈ copies w i then ⟨⟨i,b⟩,in_labels h⟩
    else ⟨⟨i,a i⟩,mem_sigma.mpr ⟨mem_univ _,ha i⟩⟩
  have hv (i b) (h : b ∈ copies w i) : (f i b).val = ⟨i,b⟩ := by simp [f,h]
  refine trace_obstruction hk hr hb hd hd' hw he hx (fun i b => Y (f i b))
    (fun _ _ => hy _) ?_ ?_
  · intro i e h
    obtain ⟨h₁,h₂⟩ := (hx i).endpoints e h
    have hm : f i e.2 ∈ G.adj (f i e.1) := by
      rw [hG,hv _ _ h₁,hv _ _ h₂,adjacent_iff]
      refine ⟨fun heq => ht i e h ?_,.inr ⟨rfl,linked_iff.mpr (.inl h)⟩⟩
      exact (eq_of_heq (Sigma.mk.inj heq).2).symm
    have heq : (f i e.1).val.1 = (f i e.2).val.1 := by rw [hv _ _ h₁,hv _ _ h₂]
    exact hi (f i e.1) (f i e.2) hm heq
  · intro i j l h
    have hne : i ≠ j := by
      rintro rfl
      rw [hw₀] at h
      omega
    have h₁ : (⟨j,l⟩ : CopyIndex k) ∈ copies w i := by simp [copies,h]
    have h₂ : (⟨i,l⟩ : CopyIndex k) ∈ copies w j := by simp [copies,hws j i,h]
    apply ho (f i ⟨j,l⟩) (f j ⟨i,l⟩)
    · rw [hG,hv _ _ h₁,hv _ _ h₂,adjacent_iff]
      exact ⟨fun e => hne (Sigma.mk.inj e).1.symm,.inl rfl⟩
    · rw [hf,hv _ _ h₁,hv _ _ h₂]
      exact same_mate _
    · rw [hv _ _ h₁,hv _ _ h₂]
      exact hne

theorem input_lower (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) (he : 0 ≤ ε)
    (ht : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (X : Fin k → Block K n r) (hX : ∀ i, (X i)ᴴ * X i = 1)
    (hM : ∀ i j, 0 < w i j → (X i)ᴴ * X j = 0) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d-B.trace)*(24*4000*20*ε)) ≤
      (gramCost (r := fun _ => r) G (fun v => X v.val.1) ε:ℝ) := by
  obtain ⟨Y,hY,hY'⟩ := gram_attained (r := fun _ => r) G (X := fun v => X v.val.1) (fun _ => hX _) he
  apply rows_lower hk hr hb hd hd' hw he ht hx hG hf Y hY
  · intro u v hu hh
    apply op_trace
    have hl := (hY' u v hu).2
    simp only [cross,hh,hX] at hl
    exact hl
  · intro u v hm hh hn
    have h := (adjacent_iff.mp ((hG u v).mp hm)).2.resolve_right
      (fun he => hn he.1.symm)
    have hmem : u.val.2 ∈ row w u.val.1 := (mem_sigma.mp u.property).2
    have hu : u.val.2 ∈ copies w u.val.1 := by
      unfold row at hmem
      split at hmem
      · exact hmem
      · apply (hn _).elim
        rw [h]
        unfold mate
        simp only [mem_singleton] at hmem
        simp [hmem]
    have hl : u.val.2.2 < w u.val.1 u.val.2.1 := mem_range.mp (mem_sigma.mp hu).2
    rw [(hY' u v hm).1 hh]
    exact hM _ _ (by rw [h]; exact Nat.zero_lt_of_lt hl)

end BoundaryDomains.Bounds.Weighted
