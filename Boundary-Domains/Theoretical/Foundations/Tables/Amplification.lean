import Theoretical.Foundations.Tables.Transport

/-! # Repeating witnesses in one ambient space -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {d k m : ℕ} {V : Type*} {E : V → V → Prop} {F : Coeff} {z τ : ℝ}

theorem amplify_mul (k : ℕ) (A B : Square d) :
    amplify k (A*B) = amplify k A * amplify k B := by
  change reindex finProdFinEquiv finProdFinEquiv
    (blockDiagonal fun _ : Fin k => A*B) = _
  rw [blockDiagonal_mul (fun _ => A) (fun _ => B)]
  exact (submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).symm

theorem amplify_star (k : ℕ) (A : Square d) :
    amplify k Aᴴ = (amplify k A)ᴴ := by
  change reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin k => Aᴴ) =
    (reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin k => A))ᴴ
  rw [conjTranspose_reindex, blockDiagonal_conjTranspose]

theorem amplify_rank (k : ℕ) {A : Square d} (ha : IsProjection A) :
    (amplify k A).rank = A.rank*k := by
  have tr := (map_projection _ (amplify_mul k) (amplify_star k) ha).trace_eq_rank
  change (reindex finProdFinEquiv finProdFinEquiv
    (blockDiagonal fun _ : Fin k => A)).trace = _ at tr
  rw [reindex_trace, trace_blockDiagonal] at tr
  simp only [ha.trace_eq_rank, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at tr
  rw [Nat.mul_comm A.rank k]
  exact_mod_cast tr.symm

theorem Fits.amplified {P : Table V d} (h : Fits F E z P) (k : ℕ) :
    Fits F E z (fun v => amplify k (P v)) := by
  apply transport_fits _ (amplify_mul k) (amplify_star k) _ h
  intro A ha i j
  change F.admits (blockDiagonal (fun _ : Fin k => A) (finProdFinEquiv.symm i)
    (finProdFinEquiv.symm j))
  rw [blockDiagonal_apply]
  split
  · exact ha _ _
  · exact F.zero

variable [Fintype V]

theorem amplify_score {P : Table V d} (h : Fits F E z P) (hk : 0 < k) :
    score (fun v => amplify k (P v)) = score P :=
  scaled_score hk _ _ rfl fun v => amplify_rank k (h.proj v)

/-- An attained score can be transported to any positive multiple of its order. -/
theorem Reaches.multiple (h : Reaches F E z τ d) (hm : 0 < m) (hdiv : d ∣ m) :
    Reaches F E z τ m := by
  obtain ⟨k,rfl⟩ := hdiv
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  obtain ⟨_,P,hp,ht⟩ := h
  exact ⟨hm,_,hp.amplified k,by rw [amplify_score hp hk]; exact ht⟩

theorem optimum_multiple (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z)
    (hd : 0 < d) (hm : 0 < m) (hdiv : d ∣ m) :
    optimum F E d z ≤ optimum F E m z :=
  (reaches_iff hm hz).mp (((reaches_iff hd hz).mpr le_rfl).multiple hm hdiv)

end BoundaryDomains
