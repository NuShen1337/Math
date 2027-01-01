import Statement.Binary

noncomputable section
open Matrix Module
open scoped Matrix
namespace TreeRank
open PackingToRank (Vertex transfer)

universe u v
variable {V J : Type}

theorem proj_complex (H : SimpleGraph V) :
    Proj ℂ H = PackingToRank.HasRepresentation H := rfl

variable [Fintype V] [DecidableEq J]

def Board.cells (B : Board V J) (c : J) : Finset V :=
  Finset.univ.filter fun i => B.label i = c

@[simp] theorem Board.mem_cells (B : Board V J) (c : J) (i : V) :
    i ∈ B.cells c ↔ B.label i = c := by simp [Board.cells]

structure Perfect {A : Type*} [Ring A] (B : Board V J) (X : V → A) : Prop extends
    Packing B.graph X where
  full : ∀ c, ∑ i ∈ B.cells c, X i = 1

/-- Even oblique projections cannot satisfy every partition identity. -/
def Obstructed (B : Board V J) (K : Type u) [Field K] : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Nontrivial E] (X : V → End K E), Perfect B X → False

section Linear
omit [Fintype V]
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]
open LinearMap Submodule

theorem fixes {P : End K E} (hp : P * P = P) {x : E} (h : x ∈ range P) :
    P x = x := by
  obtain ⟨y, rfl⟩ := h
  exact DFunLike.congr_fun hp y

theorem kills {P Q : End K E} (hpq : P * Q = 0) : range Q ≤ ker P := by
  rintro _ ⟨y, rfl⟩
  exact DFunLike.congr_fun hpq y

/-- The sum over a clique is the identity on its span. -/
theorem sum_fixes {X : V → End K E} {s : Finset V}
    (hi : ∀ i ∈ s, X i * X i = X i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i * X j = 0)
    (U : V → Submodule K E) (hu : ∀ i, U i ≤ range (X i)) :
    s.sup U ≤ ker ((∑ i ∈ s, X i) - 1) := by
  classical
  refine Finset.sup_le fun i his x hx => ?_
  rw [mem_ker, LinearMap.sub_apply, sub_eq_zero, End.one_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem i his]
  · exact fixes (hi i his) (hu i hx)
  · exact fun j hj h => kills (ho j hj i his h) (hu i hx)

variable [FiniteDimensional K E]

/-- Dimensions add for subspaces separated by linear maps. -/
theorem dim_sep {X : V → End K E} (s : Finset V) (U : V → Submodule K E)
    (hi : ∀ i ∈ s, ∀ x ∈ U i, X i x = x)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → U j ≤ ker (X i)) :
    finrank K ↥(s.sup U) = ∑ i ∈ s, finrank K (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hk : s.sup U ≤ ker (X i) :=
      Finset.sup_le fun j hj => ho i (by simp) j (by simp [hj]) (by rintro rfl; contradiction)
    have hz : U i ⊓ s.sup U = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      exact (hi i (by simp) x hx.1).symm.trans (hk hx.2)
    have hm : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hd := finrank_sup_add_finrank_inf_eq (U i) (s.sup U)
    rw [hz, finrank_bot, add_zero] at hd
    rw [Finset.sup_insert, hd, Finset.sum_insert h,
      ih (fun j hj => hi j (hm j hj)) (fun j hj k hk => ho j (hm j hj) k (hm k hk))]

theorem dim_sum {X : V → End K E} (s : Finset V)
    (hi : ∀ i ∈ s, X i * X i = X i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i * X j = 0) :
    finrank K ↥(range (∑ i ∈ s, X i)) = ∑ i ∈ s, finrank K ↥(range (X i)) := by
  let U := fun i => range (X i)
  have hs : range (∑ i ∈ s, X i) = s.sup U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i hi' => (Finset.le_sup (f := U) hi' : U i ≤ s.sup U)
        (mem_range_self (X i) x)
    · intro x hx
      exact ⟨x, sub_eq_zero.mp (sum_fixes hi ho U (fun _ => le_rfl) hx)⟩
  rw [hs]
  exact dim_sep (X := X) s U (fun i h _ => fixes (hi i h))
    fun i hi' j hj h => kills (ho i hi' j hj h)

end Linear

end TreeRank
end

/-! # Block matrices and ranks used by the finite constructions -/

noncomputable section
namespace TreeRank
open Matrix Module
open scoped Matrix

universe u
variable {K : Type u} [Field K] {I J V : Type}

def block (A : Mat K I) (B : Mat K J) : Mat K (I ⊕ J) := fromBlocks A 0 0 B
def off (A B : Mat K I) : Mat K (I ⊕ I) := fromBlocks 0 A B 0

@[simp] theorem block_zero : block (0 : Mat K I) (0 : Mat K J) = 0 := fromBlocks_zero

theorem block_add (A C : Mat K I) (B D : Mat K J) :
    block A B + block C D = block (A + C) (B + D) := by simp [block, fromBlocks_add]

theorem block_sub (A C : Mat K I) (B D : Mat K J) :
    block A B - block C D = block (A - C) (B - D) := by
  rw [sub_eq_iff_eq_add, block_add, sub_add_cancel, sub_add_cancel]

theorem block_neg (A : Mat K I) (B : Mat K J) :
    -block A B = block (-A) (-B) := by
  rw [← zero_sub, ← block_zero, block_sub, zero_sub, zero_sub]

theorem block_smul (k : K) (A : Mat K I) (B : Mat K J) :
    k • block A B = block (k • A) (k • B) := by simp [block, fromBlocks_smul]

@[simp] theorem block_star [StarRing K] (A : Mat K I) (B : Mat K J) :
    (block A B)ᴴ = block Aᴴ Bᴴ := by simp [block, fromBlocks_conjTranspose]

@[simp] theorem off_star [StarRing K] (A B : Mat K I) :
    (off A B)ᴴ = off Bᴴ Aᴴ := by simp [off, fromBlocks_conjTranspose]

@[simp] theorem block_one [DecidableEq I] [DecidableEq J] :
    block (1 : Mat K I) (1 : Mat K J) = 1 := fromBlocks_one

section Fintype
variable [Fintype I] [Fintype J]

@[simp] theorem block_mul (A C : Mat K I) (B D : Mat K J) :
    block A B * block C D = block (A * C) (B * D) := by
  simp [block, fromBlocks_multiply]

@[simp] theorem block_off (A B C D : Mat K I) :
    block A B * off C D = off (A * C) (B * D) := by
  simp [block, off, fromBlocks_multiply]

@[simp] theorem off_block (A B C D : Mat K I) :
    off A B * block C D = off (A * D) (B * C) := by
  simp [block, off, fromBlocks_multiply]

@[simp] theorem off_mul (A B C D : Mat K I) :
    off A B * off C D = block (A * D) (B * C) := by
  simp [block, off, fromBlocks_multiply]

theorem rank_block (A : Mat K I) (B : Mat K J) :
    (block A B).rank = A.rank + B.rank := by
  let e : (I ⊕ J → K) ≃ₗ[K] ((I → K) × (J → K)) :=
    { Equiv.sumArrowEquivProdArrow I J K with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : e.toLinearMap.comp (block A B).mulVecLin =
      (A.mulVecLin.prodMap B.mulVecLin).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, mulVecLin_apply, block, fromBlocks_mulVec,
      zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  change finrank K ↥(LinearMap.range (block A B).mulVecLin) = _
  rw [(e.submoduleMap _).finrank_eq, ← LinearMap.range_comp, he,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
  rfl

variable [DecidableEq I]

def duplicate (K : Type u) [Field K] (I : Type) [DecidableEq I] [Fintype I] :
    Mat K I →+* Mat K (I ⊕ I) where
  toFun A := block A A
  map_one' := block_one
  map_mul' A B := (block_mul A B A B).symm
  map_zero' := block_zero
  map_add' A B := (block_add A B A B).symm

theorem rank_sum (X : V → Mat K I) (s : Finset V) (hi : ∀ i ∈ s, X i * X i = X i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i * X j = 0) :
    (∑ i ∈ s, X i).rank = ∑ i ∈ s, (X i).rank := by
  change finrank K ↥(LinearMap.range (Matrix.toLin' (∑ i ∈ s, X i))) = _
  rw [map_sum]
  apply dim_sum (X := fun i => Matrix.toLin' (X i))
  · intro i h
    change (X i).toLin'.comp (X i).toLin' = _
    rw [← toLin'_mul, hi i h]
  · intro i h j g hij
    change (X i).toLin'.comp (X j).toLin' = _
    rw [← toLin'_mul, ho i h j g hij, map_zero]

end Fintype

open scoped Classical in
def mask (K : Type u) [Field K] {I : Type} [DecidableEq I] (p : I → Prop) : Mat K I :=
  diagonal fun i => if p i then 1 else 0

section Mask
variable [DecidableEq I]

theorem mask_star [StarRing K] (p : I → Prop) : (mask K p)ᴴ = mask K p := by
  classical
  unfold mask
  rw [diagonal_conjTranspose]
  congr 1
  ext i
  by_cases h : p i <;> simp [h]

@[simp] theorem mask_true : mask K (fun _ : I => True) = 1 := by
  simp [mask]

theorem mask_inter [Fintype I] (p q : I → Prop) :
    mask K p * mask K q = mask K fun i => p i ∧ q i := by
  classical
  unfold mask
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : p i <;> simp [h]

@[simp] theorem mask_mul [Fintype I] (p : I → Prop) : mask K p * mask K p = mask K p := by
  rw [mask_inter]
  simp

theorem mask_disj [Fintype I] {p q : I → Prop} (h : ∀ i, p i → q i → False) :
    mask K p * mask K q = 0 := by
  classical
  rw [mask_inter]
  have hf (i) : ¬(p i ∧ q i) := fun z => h i z.1 z.2
  simp [mask, hf]

theorem rank_mask [Fintype I] (p : I → Prop) [DecidablePred p] :
    (mask K p).rank = Fintype.card {i // p i} := by
  classical
  rw [mask, rank_diagonal]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by by_cases h : p i <;> simp [h]

end Mask

end TreeRank
end

/-! # Fitting matrices and common-rank idempotents -/

noncomputable section
namespace TreeRank
open Module Matrix
open scoped Matrix

universe u v
variable {K : Type u} [Field K] {V : Type} {D r : ℕ} {H : SimpleGraph V}
  {E : Type v} [AddCommGroup E] [Module K E]

theorem from_matrices {I : Type} [Fintype I] [DecidableEq I] {X : V → Mat K I}
    (h : Packing H X) (hr : ∀ i, (X i).rank = r) : Algebraic K H (Fintype.card I) r := by
  refine ⟨I → K, inferInstance, inferInstance, inferInstance, fun i => (X i).mulVecLin,
    finrank_pi K, ⟨⟨?_, ?_⟩, hr⟩⟩
  · intro i
    change (X i).mulVecLin.comp (X i).mulVecLin = _
    rw [← mulVecLin_mul, h.idem]
  · intro i j hij
    change (X i).mulVecLin.comp (X j).mulVecLin = _
    rw [← mulVecLin_mul, h.edge i j hij, mulVecLin_zero]

theorem Proj.algebraic [StarRing K] (h : Proj K H D r) : Algebraic K H D r := by
  obtain ⟨X, h, he⟩ := h
  simpa using from_matrices (X := X) (H := H)
    ⟨fun i => (h i).2.1, he⟩ (r := r) (fun i => (h i).2.2)

section Blocks

private def rowBlock (K : Type u) [Field K] (r : ℕ) (v : V) :
    (V × Fin r → K) →ₗ[K] (Fin r → K) :=
  LinearMap.pi fun a => LinearMap.proj (v,a)

private def putBlock (K : Type u) [Field K] (r : ℕ) [DecidableEq V] (v : V) :
    (Fin r → K) →ₗ[K] (V × Fin r → K) :=
  LinearMap.pi fun p => if p.1 = v then LinearMap.proj p.2 else 0

private theorem put_single [DecidableEq V] (v : V) (a : Fin r) :
    putBlock K r v (Pi.single a 1) = Pi.single (v,a) 1 := by
  ext ⟨w,b⟩
  by_cases h : w = v
  · subst w
    simp [putBlock, Pi.single_apply]
  · simp [putBlock, h]

private theorem row_single [DecidableEq V] (v w : V) (a : Fin r) :
    rowBlock K r v (Pi.single (w,a) 1) =
      if v = w then Pi.single a 1 else 0 := by
  ext b
  by_cases h : v = w <;> simp [rowBlock, Pi.single_apply, h]

private theorem factor {U : V → (Fin r → K) →ₗ[K] E} {W : V → E →ₗ[K] (Fin r → K)}
    (hw : ∀ v, (W v).comp (U v) = LinearMap.id)
    (hz : ∀ v w, H.Adj v w → (W v).comp (U w) = 0) :
    Uniform H (fun v => (U v).comp (W v)) r := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    ext x
    exact congrArg (U i) (DFunLike.congr_fun (hw i) (W i x))
  · intro i j hij
    ext x
    exact (congrArg (U i) (DFunLike.congr_fun (hz i j hij) (W j x))).trans (map_zero _)
  · intro i
    have hl : Function.LeftInverse (W i) (U i) := fun x => DFunLike.congr_fun (hw i) x
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hl.surjective),
      LinearMap.finrank_range_of_inj hl.injective, finrank_pi, Fintype.card_fin]

variable [Fintype V]

/-- Factor through the column space. This direction keeps the exact rank. -/
theorem Fit.algebraic (h : Fit K Hᶜ D r) : Algebraic K H D r := by
  classical
  obtain ⟨M, hd, hz, hr⟩ := h
  let S := LinearMap.range M.mulVecLin
  let U := fun v => M.mulVecLin.rangeRestrict.comp (putBlock K r v)
  let W := fun v => (rowBlock K r v).comp S.subtype
  have hentry (v w : V) (a b : Fin r) :
      LinearMap.toMatrix' ((W v).comp (U w)) a b = M (v,a) (w,b) := by
    rw [LinearMap.toMatrix'_apply]
    change (M.mulVecLin (putBlock K r w (Pi.single b 1))) (v,a) = _
    rw [put_single, mulVecLin_apply, mulVec_single_one]
    rfl
  refine ⟨S, inferInstance, inferInstance, inferInstance, _, hr,
    factor (U := U) (W := W) ?_ ?_⟩
  · intro v
    apply LinearMap.toMatrix'.injective
    ext a b
    rw [hentry, hd, LinearMap.toMatrix'_apply]
    simp [Pi.single_apply]
  · intro v w hvw
    apply LinearMap.toMatrix'.injective
    ext a b
    rw [hentry, hz v w hvw.ne (fun h => ((H.compl_adj v w).mp h).2 hvw), map_zero]
    rfl

private theorem make_fit [FiniteDimensional K E]
    (U : V → (Fin r → K) →ₗ[K] E) (W : V → E →ₗ[K] (Fin r → K))
    (hw : ∀ v, (W v).comp (U v) = LinearMap.id)
    (hz : ∀ v w, H.Adj v w → (W v).comp (U w) = 0) :
    ∃ d ≤ finrank K E, Fit K Hᶜ d r := by
  classical
  let L : (V × Fin r → K) →ₗ[K] E := ∑ v, (U v).comp (rowBlock K r v)
  let R : E →ₗ[K] (V × Fin r → K) :=
    LinearMap.pi fun p => (LinearMap.proj p.2).comp (W p.1)
  let M := LinearMap.toMatrix' (R.comp L)
  have hL (w : V) (b : Fin r) : L (Pi.single (w,b) 1) = U w (Pi.single b 1) := by
    unfold L
    rw [LinearMap.sum_apply, Finset.sum_eq_single w]
    · simp [row_single]
    · intro v _ hv
      simp [row_single, hv]
    · simp
  have hentry (v w : V) (a b : Fin r) :
      M (v,a) (w,b) = ((W v).comp (U w)) (Pi.single b 1) a := by
    unfold M
    rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, hL]
    rfl
  refine ⟨M.rank, ?_, M, ?_, ?_, rfl⟩
  · change finrank K ↥(LinearMap.range M.toLin') ≤ _
    unfold M
    rw [toLin'_toMatrix']
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range L R)).trans
      (LinearMap.finrank_range_le R)
  · intro v a b
    rw [hentry, hw]
    simp [Pi.single_apply]
  · intro v w hvw h a b
    have he : H.Adj v w := by
      by_contra hn
      exact h ((H.compl_adj v w).mpr ⟨hvw, hn⟩)
    rw [hentry, hz v w he]
    rfl

/-- An algebraic representation produces an actual block fitting matrix. -/
theorem Algebraic.fit (h : Algebraic K H D r) : ∃ d ≤ D, Fit K Hᶜ d r := by
  obtain ⟨E, _, _, _, X, rfl, hx⟩ := h
  let S := fun v => LinearMap.range (X v)
  let e (v : V) : (Fin r → K) ≃ₗ[K] S v :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, ← hx.dim v])
  let U := fun v => (S v).subtype.comp (e v).toLinearMap
  let W := fun v => (e v).symm.toLinearMap.comp (X v).rangeRestrict
  apply make_fit U W
  · intro v
    apply LinearMap.ext
    intro x
    change (e v).symm ((X v).rangeRestrict (e v x)) = x
    rw [show (X v).rangeRestrict (e v x) = e v x from
      Subtype.ext (fixes (hx.idem v) (e v x).property), LinearEquiv.symm_apply_apply]
  · intro v w h
    apply LinearMap.ext
    intro x
    change (e v).symm ((X v).rangeRestrict (e w x)) = 0
    rw [show (X v).rangeRestrict (e w x) = 0 from
      Subtype.ext (kills (hx.edge v w h) (e w x).property), map_zero]

end Blocks

end TreeRank
end
