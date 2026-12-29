import Paper.Bounds.SerialBounds.SixPorts
import Paper.Bounds.GramTree.SharpUnitBag

/-! # Exact path dimensions and the inconsistent triangle -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Classical

variable {F : Coeff} {d n : ℕ}

theorem pair_criterion :
    d ∈ sizes F (lastGram (scalarUnit 0) ((7:ℂ)/16)) ↔
      ∃ X Y : Block ℂ d 1, Entries F X ∧ Entries F Y ∧ Xᴴ*X = 1 ∧ Yᴴ*Y = 1 ∧
        Xᴴ*Y = scalarUnit 0 := by
  rw [lastGram,scalar_gram]
  constructor
  · rintro ⟨A,ha,he⟩
    have h (i j) := congrFun (congrFun he i) j
    refine ⟨A.submatrix id Sum.inl,A.submatrix id Sum.inr,
      fun i j => ha i (.inl j),fun i j => ha i (.inr j),?_,?_,?_⟩
    · exact Matrix.ext fun i j => h (.inl i) (.inl j)
    · exact Matrix.ext fun i j => h (.inr i) (.inr j)
    · exact Matrix.ext fun i j => h (.inl i) (.inr j)
  · rintro ⟨X,Y,hx,hy,hu,hv,h⟩
    let A : Matrix (Fin d) (Fin 1 ⊕ Fin 1) ℂ := of fun i => Sum.elim (X i) (Y i)
    have h' := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at h'
    refine ⟨A,?_,?_⟩
    · rintro i (j|j)
      · exact hx i j
      · exact hy i j
    · ext (i|i) (j|j)
      · exact congrFun (congrFun hu i) j
      · exact congrFun (congrFun h i) j
      · exact congrFun (congrFun h' i) j
      · exact congrFun (congrFun hv i) j

theorem path_dimension (F : Coeff) (hn : 0 < n) :
    IsLeast {d | ∃ X : ℕ → Block ℂ d 1,
      (∀ i ≤ n, Entries F (X i) ∧ (X i)ᴴ * X i = 1) ∧
      ∀ i < n, (X i)ᴴ * X (i+1) = scalarUnit 0} (2 + extra F) := by
  have h := (sharp_unit_bag F 0).2.2.2.2
  constructor
  · obtain ⟨X,Y,hx,hy,hu,hv,hxy⟩ := pair_criterion.mp h.1
    have he : (scalarUnit 0)ᴴ = scalarUnit 0 := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [scalarUnit,Matrix.one_apply]
    have hyx := congrArg Matrix.conjTranspose hxy
    rw [conjTranspose_mul,conjTranspose_conjTranspose,he] at hyx
    refine ⟨fun i => if i%2 = 0 then X else Y,?_,?_⟩
    · intro i _
      dsimp only
      split
      · exact ⟨hx,hu⟩
      · exact ⟨hy,hv⟩
    · intro i _
      dsimp only
      by_cases hi : i%2 = 0
      · rw [ite_eq_left hi,ite_eq_right (by omega : (i+1)%2 ≠ 0)]
        exact hxy
      · rw [ite_eq_right hi,ite_eq_left (by omega : (i+1)%2 = 0)]
        exact hyx
  · rintro m ⟨X,hX,he⟩
    exact h.2 (pair_criterion.mpr ⟨X 0,X 1,(hX 0 (by omega)).1,(hX 1 hn).1,
      (hX 0 (by omega)).2,(hX 1 hn).2,he 0 hn⟩)

theorem all_path_orders (F : Coeff) (n : ℕ) :
    IsLeast {d | ∃ X : ℕ → Block ℂ d 1,
      (∀ i ≤ n, Entries F (X i) ∧ (X i)ᴴ * X i = 1) ∧
      ∀ i < n, (X i)ᴴ * X (i+1) = scalarUnit 0}
      (if n = 0 then 1 else 2 + extra F) := by
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    constructor
    · have he : Entries F (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        intro i j
        fin_cases i
        fin_cases j
        simpa using F.one
      exact ⟨fun _ => 1,fun _ _ => ⟨he,by simp⟩,fun _ h => by omega⟩
    rintro m ⟨X,hX,_⟩
    by_contra! h
    have hm : m = 0 := by omega
    subst m
    have he := congrFun (congrFun (hX 0 le_rfl).2 (0 : Fin 1)) 0
    simp [Matrix.mul_apply] at he
  rw [ite_eq_right hn]
  exact path_dimension F (Nat.pos_of_ne_zero hn)

theorem triangle_inconsistent (K : Type) [RCLike K] (d : ℕ) :
    (∃ X Y : Block K 1 1, Xᴴ*X = 1 ∧ Yᴴ*Y = 1 ∧ Xᴴ*Y = -1) ∧
      ¬ ∃ X Y Z : Block K d 1, Xᴴ*X = 1 ∧ Yᴴ*Y = 1 ∧ Zᴴ*Z = 1 ∧
        Xᴴ*Y = -1 ∧ Yᴴ*Z = -1 ∧ Xᴴ*Z = -1 := by
  refine ⟨⟨1,-1,by simp⟩,?_⟩
  rintro ⟨X,Y,Z,hx,hy,hz,hxy,hyz,hxz⟩
  have h : X = -Y := Sparse.identity_cross hx (by simp [hy]) (by simp [hxy])
  rw [h,conjTranspose_neg,Matrix.neg_mul,hyz,neg_neg] at hxz
  have hf := congrFun (congrFun hxz (0:Fin 1)) 0
  norm_num at hf

end BoundaryDomains.Bounds.Bag
