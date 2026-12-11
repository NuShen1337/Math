import Theoretical.Source.SourcePromisePadding
import MathlibImports

/-!
# Rank preservation for actual original-promise padding

Rank is the ordinary rational rank of the integer matrix. The proof projects
the repeated matrix's image into independent copies of the original image;
zero columns and duplicate rows are explicit matrix factorizations.
-/
namespace NuSeal.SourcePromise
open scoped BigOperators

def rationalMatrix {r t : Nat} (S : Fin t → Fin r → Int) :
    Matrix (Fin t) (Fin r) ℚ := fun j i => (S j i : ℚ)

noncomputable def rationalRank {r t : Nat} (S : Fin t → Fin r → Int) : Nat :=
  (rationalMatrix S).rank

theorem repeated_rational_row {r t a : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (a * r) → ℚ) (b : Fin a) (j : Fin t) :
    (rationalMatrix (repeatedMatrix S a)).mulVec x (finProdFinEquiv (b, j)) =
      (rationalMatrix S).mulVec (fun i => x (finProdFinEquiv (b, i))) j := by
  unfold Matrix.mulVec dotProduct rationalMatrix repeatedMatrix
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin a × Fin r ≃ Fin (a * r))]
  simp [Fintype.sum_prod_type]

/-- An actual linear embedding of the repeated image into a product of images. -/
noncomputable def repeatedRangeProjection {r t : Nat} (S : Fin t → Fin r → Int)
    (a : Nat) :
    LinearMap.range (rationalMatrix (repeatedMatrix S a)).mulVecLin →ₗ[ℚ]
      (Fin a → LinearMap.range (rationalMatrix S).mulVecLin) where
  toFun v b := ⟨fun j => v.val (finProdFinEquiv (b, j)), by
    obtain ⟨x, hx⟩ := v.property
    refine ⟨fun i => x (finProdFinEquiv (b, i)), ?_⟩
    funext j
    rw [← hx]
    exact (repeated_rational_row S x b j).symm⟩
  map_add' v w := by ext b j; rfl
  map_smul' c v := by ext b j; rfl

theorem repeatedRangeProjection_injective {r t : Nat} (S : Fin t → Fin r → Int)
    (a : Nat) : Function.Injective (repeatedRangeProjection S a) := by
  intro v w h
  apply Subtype.ext
  funext j
  obtain ⟨bj, rfl⟩ := finProdFinEquiv.surjective j
  exact congrArg (fun f => (f bj.1).val bj.2) h

theorem repeated_rank_le {r t : Nat} (S : Fin t → Fin r → Int) (a : Nat) :
    rationalRank (repeatedMatrix S a) ≤ a * rationalRank S := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (repeatedRangeProjection_injective S a)
  simpa [rationalRank, Matrix.rank, Module.finrank_pi_fintype] using h

/-- The column restriction map implementing zero-column extension. -/
def prefixColumns (r z : Nat) : Matrix (Fin r) (Fin (r + z)) ℚ :=
  fun i j => if j = Fin.castAdd z i then 1 else 0

theorem zeroColumns_factorization {r t : Nat} (S : Fin t → Fin r → Int) (z : Nat) :
    rationalMatrix (zeroColumns S z) = rationalMatrix S * prefixColumns r z := by
  ext j i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [rationalMatrix, zeroColumns, Matrix.mul_apply, prefixColumns,
      Fin.castAdd_inj]
  · have hne : ∀ x : Fin r, Fin.natAdd r i ≠ Fin.castAdd z x := by
      intro x h
      have := congrArg Fin.val h
      change r + i.val = x.val at this
      omega
    simp [rationalMatrix, zeroColumns, Matrix.mul_apply, prefixColumns, hne]

theorem zeroColumns_rank_le {r t : Nat} (S : Fin t → Fin r → Int) (z : Nat) :
    rationalRank (zeroColumns S z) ≤ rationalRank S := by
  unfold rationalRank
  rw [zeroColumns_factorization]
  exact Matrix.rank_mul_le_left _ _

/-- Rows beyond the old row count select row zero of the existing matrix. -/
def duplicateRowSelector (t w : Nat) (ht : 0 < t) :
    Matrix (Fin (t + w)) (Fin t) ℚ :=
  Fin.append (fun j i => if i = j then 1 else 0)
    (fun _ i => if i = ⟨0, ht⟩ then 1 else 0)

theorem duplicateRows_factorization {r t : Nat} (S : Fin t → Fin r → Int)
    (w : Nat) (ht : 0 < t) :
    rationalMatrix (duplicateRows S w ht) = duplicateRowSelector t w ht * rationalMatrix S := by
  ext j i
  rw [Matrix.mul_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [rationalMatrix, duplicateRows, duplicateRowSelector]
  · simp [rationalMatrix, duplicateRows, duplicateRowSelector]

theorem duplicateRows_rank_le {r t : Nat} (S : Fin t → Fin r → Int)
    (w : Nat) (ht : 0 < t) :
    rationalRank (duplicateRows S w ht) ≤ rationalRank S := by
  unfold rationalRank
  rw [duplicateRows_factorization]
  exact Matrix.rank_mul_le_right _ _

theorem castMatrix_rank {r t R T : Nat} (S : Fin t → Fin r → Int)
    (hr : r = R) (ht : t = T) : rationalRank (castMatrix S hr ht) = rationalRank S := by
  subst R
  subst T
  rfl

/-- Actual upward padding increases rational rank by at most the copy count. -/
theorem upwardMatrix_rank_le (N M : Nat) (hN : 0 < N) (hNM : N ≤ M) (hdvd : N ∣ M)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int) :
    rationalRank (upwardMatrix N M hN hNM hdvd S) ≤ M / N * rationalRank S := by
  unfold upwardMatrix
  rw [castMatrix_rank]
  exact (duplicateRows_rank_le _ _ _).trans
    ((zeroColumns_rank_le _ _).trans (repeated_rank_le _ _))

/-- The stated original rank promise survives upward padding. -/
theorem upwardMatrix_rank_promise (N M : Nat) (hN : 0 < N) (hNM : N ≤ M)
    (hdvd : N ∣ M) (S : Fin (N ^ 2) → Fin (N ^ 2) → Int)
    (hRank : 16 * rationalRank S ≤ N ^ 2) :
    16 * rationalRank (upwardMatrix N M hN hNM hdvd S) ≤ M ^ 2 := by
  have hr := upwardMatrix_rank_le N M hN hNM hdvd S
  have hmul := Nat.mul_le_mul_left (M / N) hRank
  have hdim := (upward_block_dimension N M hN hNM hdvd).2
  nlinarith

end NuSeal.SourcePromise
