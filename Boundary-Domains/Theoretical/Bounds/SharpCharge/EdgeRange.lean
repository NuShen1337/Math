import Theoretical.Bounds.SharpCharge.SourceRange

/-! # Counting the actual real dimensions of a Hermitian edge target -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor Module Inertia Flow
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n : ℕ} {p w a b L : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {H : Square d}

theorem pair_entry (hS : ∀ i j, E i j → E j i) (ha : Hᴴ = H)
    (i j : V) (a : Fin (r i)) (b : Fin (r j)) :
    (test E W H) ⟨j,i,b,a⟩ = star ((test E W H) ⟨i,j,a,b⟩) := by
  by_cases he : E i j
  · have hf := hS i j he
    have ht : ((W i)ᴴ*H*W j)ᴴ = (W j)ᴴ*H*W i := by
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha,
        ← Matrix.mul_assoc]
    have hx := congrArg (fun B => B b a) ht.symm
    simpa only [test,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
      ite_eq_left he,ite_eq_left hf,conjTranspose_apply] using hx
  · have hf : ¬ E j i := fun k => he (hS _ _ k)
    simp [test,he,hf]

theorem pairCode_detects (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i)
    (ha : Hᴴ = H) (hc : pairCode r (test E W H) = 0) : test E W H = 0 := by
  ext ⟨i,j,a,b⟩
  by_cases he : i = j
  · subst j
    simp [test,hL]
  have h₁ := congrFun hc ⟨i,⟨j,Ne.symm he⟩,a,b⟩
  have h₂ := congrFun hc ⟨j,⟨i,he⟩,b,a⟩
  simp only [pairCode,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at h₁ h₂
  rw [pair_entry hS ha i j,Complex.star_def,Complex.conj_re,Complex.conj_im] at h₂
  change (test E W H) ⟨i,j,a,b⟩ = 0
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

variable [Fintype V]

theorem pair_count (hr : ∀ i, r i ≤ n) :
    Fintype.card (PairIndex r) ≤ Fintype.card V * (Fintype.card V - 1) * n^2 := by
  simp only [PairIndex,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  have h (i : V) : Fintype.card {j : V // j ≠ i} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun j : V => j = i),Fintype.card_subtype_eq]
  apply le_trans (b:=∑ _ : V, (Fintype.card V - 1)*n^2)
  · refine sum_le_sum fun i _ => ?_
    apply le_trans (b:=∑ _ : {j : V // j ≠ i}, n^2)
    · exact sum_le_sum fun j _ => by rw [sq]; exact Nat.mul_le_mul (hr i) (hr j.val)
    simp [h]
  simp [Nat.mul_assoc]

theorem target_inertia (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i)
    (hr : ∀ i, r i ≤ n) (U : Block ℂ d n) (W : Frames ℂ d r) (p : ℝ) :
    inertia E U W p ≤ Fintype.card V * (Fintype.card V - 1) * n^2 := by
  let S := LinearMap.range (secondMap E U W)
  let A := (pairCode r).comp S.subtype
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨_,⟨x,rfl⟩⟩ hx
    have h := unpack_hermitian x
    have hh : (unpack d x - sandwich U (compress U (unpack d x)))ᴴ =
        unpack d x - sandwich U (compress U (unpack d x)) := by
      rw [conjTranspose_sub,h,sandwich_hermitian U (compress_hermitian U h)]
    exact Subtype.ext (pairCode_detects hL hS (W:=W) hh (LinearMap.mem_ker.mp hx))
  have hj := A.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at hj
  exact (index_range (firstMap E U W) (secondMap E U W) p).trans (hj.trans (pair_count hr))

end BoundaryDomains.Bounds.Budget
