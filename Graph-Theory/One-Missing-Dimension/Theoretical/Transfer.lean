import Theoretical.Models

/-! # The lower bound and equality case of the packing transfer over a field -/

noncomputable section
namespace TreeRank
open PackingToRank (Vertex transfer)
open Module LinearMap Submodule

universe u v
variable {V J : Type} {K : Type u} [Field K]
    {E : Type v} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

private theorem growth (B X : V → End K E) (R L : Submodule K E)
    (hR : R = ⨅ i, ker (B i)) (hL : L ≤ R)
    (hU : ∀ i, range (X i) ⊓ R ≤ L)
    (hbx : ∀ i j, i ≠ j → B i * X j = 0) (s : Finset V) :
    finrank K ↥(L ⊔ s.sup (fun i => range (X i))) +
      (∑ i ∈ s, finrank K ↥(range (X i) ⊓ R)) =
      finrank K L + ∑ i ∈ s, finrank K ↥(range (X i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.sum_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    have hLB : L ≤ ker (B i) := (hL.trans_eq hR).trans (iInf_le _ i)
    have hold : L ⊔ s.sup (fun j => range (X j)) ≤ ker (B i) :=
      sup_le hLB (Finset.sup_le fun j hj => kills (hbx i j (by rintro rfl; contradiction)))
    have he : range (X i) ⊓ (L ⊔ s.sup (fun j => range (X j))) = range (X i) ⊓ R := by
      refine le_antisymm (le_inf inf_le_left ?_)
        (le_inf inf_le_left ((hU i).trans le_sup_left))
      rw [hR]
      refine le_iInf fun j => ?_
      by_cases hij : j = i
      · subst j
        exact inf_le_right.trans hold
      exact inf_le_left.trans (kills (hbx j i hij))
    have hd := finrank_sup_add_finrank_inf_eq (range (X i))
      (L ⊔ s.sup (fun j => range (X j)))
    rw [he] at hd
    rw [Finset.sup_insert, sup_left_comm L, Finset.sum_insert hi, Finset.sum_insert hi]
    omega

variable [Fintype V] [DecidableEq J] {B : Board V J}

def spanCell (B : Board V J) (X : V → End K E) (R : Submodule K E) (c : J) :=
  (B.cells c).sup fun i => range (X i) ⊓ R

omit [FiniteDimensional K E] in
theorem spanCell_le (B : Board V J) (X : V → End K E) (R : Submodule K E) (c : J) :
    spanCell B X R c ≤ R := Finset.sup_le fun _ _ => inf_le_right

omit [FiniteDimensional K E] in
theorem cell_edge {X : V → End K E} (hx : Packing B.graph X)
    (c : J) (i : V) (hi : i ∈ B.cells c) (j : V) (hj : j ∈ B.cells c) (h : i ≠ j) :
    X i * X j = 0 :=
  hx.edge i j (B.adjacent i j (((B.mem_cells c i).mp hi).trans
    ((B.mem_cells c j).mp hj).symm) h)

theorem spanCell_dim {X : V → End K E} (hx : Packing B.graph X)
    (R : Submodule K E) (c : J) :
    finrank K ↥(spanCell B X R c) = ∑ i ∈ B.cells c, finrank K ↥(range (X i) ⊓ R) :=
  dim_sep (X := X) _ _ (fun i _ _ h => fixes (hx.idem i) h.1)
    (fun i hi j hj hij => inf_le_left.trans (kills (cell_edge (B := B) hx c i hi j hj hij)))

omit [FiniteDimensional K E] in
/-- A saturated clique acts on R by a resolution of the identity. -/
theorem restrict_perfect {X : V → End K E} (hx : Packing B.graph X)
    (R : Submodule K E) (hs : ∀ c, spanCell B X R c = R) :
    ∃ Y : V → End K R, Perfect B Y := by
  have hres (i : V) : ∀ x ∈ R, X i x ∈ R := by
    suffices ht : spanCell B X R (B.label i) ≤ R.comap (X i) by
      rw [hs] at ht
      exact fun _ => @ht _
    refine Finset.sup_le fun j hj x hx' => ?_
    change X i x ∈ R
    by_cases h : i = j
    · subst j
      rw [fixes (hx.idem i) hx'.1]
      exact hx'.2
    · have hz : X i x = 0 := kills (cell_edge (B := B) hx (B.label i)
        i (by simp) j hj h) hx'.1
      rw [hz]
      exact R.zero_mem
  let Y := fun i => (X i).restrict (hres i)
  refine ⟨Y, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (hx.idem i) x.val)
  · intro i j h
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (hx.edge i j h) x.val)
  · intro c
    have ht : spanCell B X R c ≤ ker ((∑ i ∈ B.cells c, X i) - 1) :=
      sum_fixes (fun i _ => hx.idem i) (cell_edge (B := B) hx c) _ (fun _ => inf_le_left)
    rw [hs] at ht
    apply LinearMap.ext
    intro x
    have he : (∑ i ∈ B.cells c, X i) x.val = x.val := sub_eq_zero.mp (ht x.property)
    apply Subtype.ext
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    rw [LinearMap.sum_apply] at he
    exact he

variable [Fintype J]

/-- Missing dimension in any cell is bounded by the global deficit. -/
private theorem deficit [Nontrivial J] (s : J → ℕ) (r m l : ℕ)
    (hs : ∀ j, s j ≤ l) (hl : l ≤ m) (h : r + l ≤ m + ∑ j, s j) (j : J) :
    r + m ≤ Fintype.card J * m + s j := by
  obtain ⟨k, hk⟩ := exists_ne j
  have ht : ∑ i, (s i + (if i = k then m - l else 0) +
      (if i = j then m - s j else 0)) ≤ ∑ _ : J, m := by
    apply Finset.sum_le_sum
    intro i _
    have := hs i
    split_ifs with h₁ h₂ <;> subst_vars <;> first | omega | contradiction
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ, smul_eq_mul] at ht
  have := hs j
  omega

theorem extract [Nontrivial J] {r : ℕ} {P : Vertex V → End K E}
    (h : Uniform (transfer B.graph) P r) :
    ∃ (X : V → End K E) (R : Submodule K E), Packing B.graph X ∧
      finrank K E = Fintype.card V * r + finrank K R ∧
      ∀ j, r + finrank K R ≤ Fintype.card J * finrank K R +
        finrank K ↥(spanCell B X R j) := by
  classical
  let A := fun i => P (some (.inl i))
  let X := fun i => P (some (.inr i))
  let C := P none
  let R := ker (∑ i, A i)
  let U := fun i => range (X i) ⊓ R
  let L := Finset.univ.sup U
  have haa (i j : V) (hij : i ≠ j) : A i * A j = 0 := h.edge _ _ hij
  have hax (i j : V) (hij : i ≠ j) : A i * X j = 0 := h.edge _ _ hij
  have hcx (i : V) : C * X i = 0 := h.edge _ _ trivial
  have hx : Packing B.graph X :=
    ⟨fun i => h.idem _, fun i j he => h.edge _ _ he⟩
  have hR : R = ⨅ i, ker (A i) := by
    apply le_antisymm
    · refine le_iInf fun i x h' => ?_
      have he : A i * (∑ j, A j) = A i := by
        rw [Finset.mul_sum, Finset.sum_eq_single i, show A i * A i = A i by exact h.idem _]
        · exact fun j _ hj => haa i j hj.symm
        · simp
      rw [mem_ker, ← he, End.mul_apply, show (∑ j, A j) x = 0 from h', map_zero]
    · intro x h'
      change (∑ j, A j) x = 0
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => (iInf_le (fun i => ker (A i)) i :
        (⨅ i, ker (A i)) ≤ ker (A i)) h'
  have hd : finrank K E = Fintype.card V * r + finrank K R := by
    have he := LinearMap.finrank_range_add_finrank_ker (∑ i, A i)
    rw [dim_sum (X := A) _ (fun i _ => h.idem _) (fun i _ j _ => haa i j),
      Finset.sum_congr rfl (g := fun _ => r) (fun i _ => h.dim _),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at he
    exact he.symm
  refine ⟨X, R, hx, hd, ?_⟩
  have hl : L ≤ R := Finset.sup_le fun _ _ => inf_le_right
  have hlu (i) : U i ≤ L := Finset.le_sup (f := U) (Finset.mem_univ i)
  have hY : L ⊔ Finset.univ.sup (fun i => range (X i)) ≤ ker C :=
    sup_le (Finset.sup_le fun i _ => inf_le_left.trans (kills (hcx i)))
      (Finset.sup_le fun i _ => kills (hcx i))
  have hs (c) : finrank K ↥(spanCell B X R c) ≤ finrank K L :=
    Submodule.finrank_mono (Finset.sup_le fun i _ => hlu i)
  refine deficit (fun c => finrank K ↥(spanCell B X R c)) r (finrank K R)
    (finrank K L) hs (Submodule.finrank_mono hl) ?_
  simp_rw [spanCell_dim (B := B) hx R]
  rw [show (∑ c, ∑ i ∈ B.cells c, finrank K ↥(range (X i) ⊓ R)) =
    ∑ i, finrank K ↥(range (X i) ⊓ R) from Finset.sum_fiberwise _ _ _]
  have hg := growth A X R L hR hl hlu hax Finset.univ
  rw [Finset.sum_congr rfl (g := fun _ => r) (fun i _ => show finrank K ↥(range (X i)) = r
    from h.dim _), Finset.sum_const, Finset.card_univ, smul_eq_mul] at hg
  have hc := LinearMap.finrank_range_add_finrank_ker C
  rw [show finrank K ↥(range C) = r from h.dim _] at hc
  have hy := Submodule.finrank_mono hY
  omega

/-- The integral lower bound. Its strictness uses only the equality case. -/
theorem lower [Nontrivial J] (ho : Obstructed B K) {D r : ℕ} (hr : 0 < r)
    (h : Algebraic K (transfer B.graph) D r) :
    ∃ m, D = Fintype.card V * r + m ∧ r < Fintype.card J * m := by
  obtain ⟨E, _, _, _, P, rfl, hp⟩ := h
  obtain ⟨X, R, hx, hd, hs⟩ := extract (B := B) hp
  refine ⟨finrank K R, hd, ?_⟩
  by_contra! hle
  have hi (c : J) : spanCell B X R c = R := by
    have hl := spanCell_le B X R c
    apply Submodule.eq_of_le_of_finrank_eq hl
    have := Submodule.finrank_mono hl
    have := hs c
    omega
  have hm : 0 < finrank K R := by
    obtain ⟨c⟩ := (inferInstance : Nonempty J)
    have ht := hs c
    rw [hi c] at ht
    by_contra! hz
    rw [show finrank K R = 0 by omega, mul_zero] at ht
    omega
  let := (finrank_pos_iff (R := K) (M := ↥R)).mp hm
  obtain ⟨Y, hy⟩ := restrict_perfect (B := B) hx R hi
  exact ho R Y hy

end TreeRank
end

/-! # A rank-preserving packing transfer for the simultaneous upper bounds -/

noncomputable section
namespace TreeRank
open PackingToRank (Vertex transfer transferAdj)
open Matrix Module
open scoped Matrix

universe u
variable {K : Type u} [Field K] [StarRing K] {I V : Type} [DecidableEq I] [Fintype I]
    {H : SimpleGraph V} {r : ℕ}

theorem reindex_proj {A : V → Mat K I} (h : OrthPacking H A) (hr : ∀ i, (A i).rank = r) :
    Proj K H (Fintype.card I) r := by
  let e := Fintype.equivFin I
  let f := Matrix.reindexAlgEquiv K K e
  refine ⟨fun i => f (A i), fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · change (reindex e e (A i))ᴴ = reindex e e (A i)
    rw [conjTranspose_reindex, h.symm]
  · rw [← map_mul, h.idem]
  · exact (rank_reindex e e (A i)).trans (hr i)
  · intro i j hij
    rw [← map_mul, h.edge i j hij, map_zero]

private abbrev Slot (a : V → ℕ) := Σ i, Fin (a i)

private def fiberEq (a : V → ℕ) (i : V) :
    Fin (a i) ≃ {p : Slot a // p.1 = i} where
  toFun k := ⟨⟨i,k⟩, rfl⟩
  invFun p := Fin.cast (congrArg a p.property) p.val.2
  left_inv k := rfl
  right_inv := by rintro ⟨⟨j,k⟩,h⟩; change j = i at h; subst j; rfl

private def diagEq (a : V → ℕ) :
    Slot a ≃ {p : V × Slot a // p.1 = p.2.1} where
  toFun s := ⟨(s.1,s),rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨i,s⟩,h⟩; exact Subtype.ext (Prod.ext h.symm rfl)

private def rowEq (a : V → ℕ) (i : V) :
    Slot a ≃ {p : V × Slot a // p.1 = i} where
  toFun s := ⟨(i,s),rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,s⟩,h⟩; exact Subtype.ext (Prod.ext h.symm rfl)

private def restEq (a : V → ℕ) (i : V) :
    {s : Slot a // ¬ s.1 = i} ≃ {p : V × Slot a // p.1 = i ∧ p.2.1 ≠ i} where
  toFun s := ⟨(i,s.val),rfl,s.property⟩
  invFun p := ⟨p.val.2,p.property.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,s⟩,h⟩; exact Subtype.ext (Prod.ext h.1.symm rfl)

variable [Fintype V]

private theorem card_slot (a : V → ℕ) : Fintype.card (Slot a) = ∑ i, a i := by
  simp [Slot, Fintype.card_sigma]

private theorem card_rest [DecidableEq V] (a : V → ℕ) (i : V) :
    a i + Fintype.card {p : V × Slot a // p.1 = i ∧ p.2.1 ≠ i} = ∑ j, a j := by
  rw [← Fintype.card_congr (restEq a i), Fintype.card_subtype_compl,
    ← Fintype.card_congr (fiberEq a i), Fintype.card_fin, card_slot]
  exact Nat.add_sub_of_le (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))

/-- Every event uses its own coordinate block. Its unused slots go to
the extra vertex, whose total rank is therefore the prescribed common rank. -/
theorem upper {A : V → Mat K I} (h : OrthPacking H A) :
    Proj K (transfer H) (Fintype.card V * (∑ i, (A i).rank) + Fintype.card I)
      (∑ i, (A i).rank) := by
  classical
  let a := fun i => (A i).rank
  let T := V × Slot a
  let c : T → Prop := fun p => p.1 = p.2.1
  let b : V → T → Prop := fun i p => p.1 = i
  let x : V → T → Prop := fun i p => p.1 = i ∧ p.2.1 ≠ i
  let P : Vertex V → Mat K (I ⊕ T)
    | none => block 0 (mask K c)
    | some (.inl i) => block 0 (mask K (b i))
    | some (.inr i) => block (A i) (mask K (x i))
  have hP : OrthPacking (transfer H) P := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (_ | (i | i)) <;> simp [P, h.idem]
    · rintro (_ | (i | i)) (_ | (j | j)) hij
      all_goals simp only [transfer, transferAdj] at hij
      all_goals simp only [P, block_mul, mul_zero, zero_mul]
      · rw [mask_disj (fun p hp hq => hq.2 (hp.symm.trans hq.1)), block_zero]
      · rw [mask_disj (fun p hp hq => hij (hp.symm.trans hq)), block_zero]
      · rw [mask_disj (fun p hp hq => hij (hp.symm.trans hq.1)), block_zero]
      · rw [mask_disj (fun p hp hq => hp.2 (hq.symm.trans hp.1)), block_zero]
      · rw [mask_disj (fun p hp hq => hij (hp.1.symm.trans hq)), block_zero]
      · rw [h.edge i j hij, mask_disj (fun p hp hq => hij.ne (hp.1.symm.trans hq.1)),
          block_zero]
    · rintro (_ | (i | i)) <;> simp [P, mask_star, h.symm]
  have hr (v) : (P v).rank = ∑ i, a i := by
    rcases v with _ | (i | i)
    · simp only [P, rank_block, rank_zero, zero_add, c, rank_mask]
      exact (Fintype.card_congr (diagEq a)).symm.trans (card_slot a)
    · simp only [P, rank_block, rank_zero, zero_add, b, rank_mask]
      exact (Fintype.card_congr (rowEq a i)).symm.trans (card_slot a)
    · simp only [P, rank_block, x, rank_mask]
      exact card_rest a i
  have hd : Fintype.card (I ⊕ T) = Fintype.card V * (∑ i, a i) + Fintype.card I := by
    rw [Fintype.card_sum, add_comm]
    unfold T
    rw [Fintype.card_prod, card_slot]
  exact hd ▸ reindex_proj hP hr

end TreeRank
end
