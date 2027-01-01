import Theoretical.Deficit
import Statement.Reader

/-! Spectral sums on incomplete panels. No auxiliary completion is needed. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- We leave the unused summand at eigenvalue zero. -/
structure Panel (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  W : Seat → Submodule ℂ E
  pair : Pairwise (fun u v => W u ⟂ W v)

@[simp] theorem pm_pos : pm false = 1 := rfl
@[simp] theorem pm_neg : pm true = -1 := rfl
@[simp] theorem pm_not (b) : pm (!b) = - pm b := by cases b <;> simp
@[simp] theorem pm_sq (b) : pm b * pm b = 1 := by cases b <;> simp

theorem pm_xor (a b) : pm (a ^^ b) = pm a * pm b := by cases a <;> cases b <;> simp

def valAt (p : Prompt) (k : Fin 3) : Seat → ℂ
  | .inl a => pm (bit p k a)
  | .inr _ => 0

namespace Panel
variable (P : Panel E)

def proj (u : Seat) : Op E := (P.W u).starProjection.toLinearMap

def op (f : Seat → ℂ) : Op E := ∑ u, f u • P.proj u

def total := P.op (fun _ => 1)

def sign (p : Prompt) (k : Fin 3) := P.op (valAt p k)

theorem proj_mem (u) (x : E) : P.proj u x ∈ P.W u :=
  (P.W u).starProjection_apply_mem x

theorem proj_eq {u} {x : E} (h : x ∈ P.W u) : P.proj u x = x :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem proj_kill {u v} (h : u ≠ v) {x : E} (hx : x ∈ P.W v) : P.proj u x = 0 :=
  (P.W u).starProjection_apply_eq_zero_iff.mpr ((P.pair h).ge hx)

theorem eigen (f : Seat → ℂ) {u} {x : E} (hx : x ∈ P.W u) : P.op f x = f u • x := by
  rw [op, LinearMap.sum_apply, Finset.sum_eq_single u]
  · rw [LinearMap.smul_apply, P.proj_eq hx]
  · intro v _ hv
    rw [LinearMap.smul_apply, P.proj_kill hv hx, smul_zero]
  · simp

theorem projected (f : Seat → ℂ) (u) (x : E) :
    P.proj u (P.op f x) = f u • P.proj u x := by
  rw [op, LinearMap.sum_apply, map_sum, Finset.sum_eq_single u]
  · rw [LinearMap.smul_apply, map_smul, P.proj_eq (P.proj_mem _ _)]
  · intro v _ hv
    rw [LinearMap.smul_apply, map_smul, P.proj_kill (Ne.symm hv) (P.proj_mem _ _), smul_zero]
  · simp

theorem mul (f g : Seat → ℂ) :
    P.op f * P.op g = P.op (fun u => f u * g u) := by
  ext x
  rw [Module.End.mul_apply, op.eq_def P g, LinearMap.sum_apply, map_sum, op.eq_def P (fun u => f u * g u),
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [LinearMap.smul_apply, map_smul, P.eigen f (P.proj_mem _ _), smul_smul, mul_comm,
    LinearMap.smul_apply]

theorem comm (f g : Seat → ℂ) : P.op f * P.op g = P.op g * P.op f := by
  rw [P.mul, P.mul]
  simp_rw [mul_comm (g _) (f _)]

theorem join (f : Seat → ℂ) : P.total * P.op f = P.op f := by
  simp [total, P.mul]

theorem total_eq (x : E) : P.total x = ∑ u, P.proj u x := by
  simp [total, op, LinearMap.sum_apply]

theorem total_error {δ : ℕ} (h : finrank ℂ E ≤ (∑ u, finrank ℂ (P.W u)) + δ) :
    rk (1 - P.total) ≤ δ := by
  rw [← PackingToRank.dim_iSup_ortho P.pair] at h
  refine rk_of_kernel (iSup_le fun u x hx => ?_) h
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, total, P.eigen _ hx, one_smul, sub_self]

theorem prod_sign (p : Prompt) (i j k : Fin 3) (b : Bool)
    (h : ∀ a, (bit p i a ^^ bit p j a) = (b ^^ bit p k a)) :
    P.sign p i * P.sign p j = pm b • P.sign p k := by
  rw [sign, sign, P.mul, sign, op, op, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro (u|u) _
  · simp only [valAt, ← pm_xor, h u, smul_smul]
  · simp [valAt]

theorem sq_eq (p : Prompt) (i j : Fin 3) :
    P.sign p i * P.sign p i = P.sign p j * P.sign p j := by
  rw [sign, sign, P.mul, P.mul]
  congr 1
  funext u
  cases u <;> simp [valAt]

theorem commute (p : Prompt) (i j : Fin 3) :
    P.sign p i * P.sign p j = P.sign p j * P.sign p i := P.comm _ _

theorem sign_on (p : Prompt) (k) {u} {x : E} (hx : x ∈ P.W (.inl u)) :
    P.sign p k x = pm (bit p k u) • x := P.eigen _ hx

theorem separate {u} {x : E} {f : Seat → ℂ} {c : ℂ} (hx : P.op f x = c • x)
    (hne : f u ≠ c) : P.proj u x = 0 := by
  have h := P.projected f u x
  rw [hx, map_smul] at h
  exact (smul_eq_zero.mp (show (f u - c) • P.proj u x = 0 by rw [sub_smul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

theorem joint (p : Prompt) (a b : Bool) {x : E}
    (ha : P.sign p 0 x = pm a • x) (hb : P.sign p 1 x = pm b • x) :
    x ∈ P.W (.inl (a,b)) := by
  have hi : P.total x = x := by
    have h := LinearMap.congr_fun (P.join (valAt p 0)) x
    rw [Module.End.mul_apply, ← sign, ha, map_smul] at h
    cases a <;> simpa using h
  rw [← hi, P.total_eq, Finset.sum_eq_single (.inl (a,b))]
  · exact P.proj_mem _ _
  · rintro (⟨c,d⟩|u) _ hv
    · by_cases hc : c = a
      · apply P.separate hb
        have hd : d ≠ b := fun e => hv (by rw [hc,e])
        change pm d ≠ pm b
        cases d <;> cases b <;> norm_num [pm] at *
      · apply P.separate ha
        change pm c ≠ pm a
        cases c <;> cases a <;> norm_num [pm] at *
    · apply P.separate ha
      cases a <;> norm_num [valAt,pm]
  · simp

end Panel

/-- The common part of two partial spectral decompositions already
intertwines the observables before any completion. -/
theorem Panel.intertwine (P Q : Panel E) (f g : Seat → ℂ)
    (h : ∀ u v, f u ≠ g v → P.W u ⟂ Q.W v) :
    P.op f * Q.total = P.total * Q.op g := by
  simp only [Panel.total, Panel.op, Finset.sum_mul, Finset.mul_sum, one_smul]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_mul_assoc, mul_smul_comm]
  by_cases e : f u = g v
  · rw [e]
  · have ht : P.proj u * Q.proj v = 0 := by
      ext x
      exact (P.W u).starProjection_apply_eq_zero_iff.mpr
        ((h u v e).ge (Q.proj_mem v x))
    rw [ht, smul_zero, smul_zero]

/-- A copy of a magic square, with a common family of public axes. -/
structure Reader (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (δ : ℕ) where
  panel : Prompt → Panel E
  publicAxes : ∀ p q k, (panel p).W (.inr k) = (panel q).W (.inr k)
  conflict : ∀ i j a b, bit (row i) j a ≠ bit (col j) i b →
    (panel (row i)).W (.inl a) ⟂ (panel (col j)).W (.inl b)
  budget : ∀ p, finrank ℂ E ≤ (∑ u, finrank ℂ ((panel p).W u)) + δ

namespace Reader
variable {δ : ℕ} (M : Reader E δ)

def R (i j : Fin 3) := (M.panel (row i)).sign (row i) j
def C (i j : Fin 3) := (M.panel (col j)).sign (col j) i

theorem link (i j) :
    M.R i j * (M.panel (col j)).total = (M.panel (row i)).total * M.C i j := by
  apply Panel.intertwine
  rintro (a|a) (b|b) h
  · exact M.conflict i j a b (fun e => h (congrArg pm e))
  · rw [M.publicAxes (col j) (row i)]
    exact (M.panel (row i)).pair (by simp)
  · rw [M.publicAxes (row i) (col j)]
    exact (M.panel (col j)).pair (by simp)
  · exact (h rfl).elim

theorem swap (i j) : Close (M.R i j) (M.C i j) (2*δ) := by
  let P := M.panel (row i)
  let Q := M.panel (col j)
  have hid : M.R i j - M.C i j =
      M.R i j * (1 - Q.total) + - ((1 - P.total) * M.C i j) := by
    rw [mul_sub, sub_mul, one_mul, mul_one, show M.R i j * Q.total = P.total * M.C i j from M.link i j]
    abel
  unfold Close
  rw [hid, two_mul]
  apply (rk_sum _ _).trans
  rw [rk_neg]
  exact Nat.add_le_add ((rk_right _ _).trans (Q.total_error (M.budget _)))
    ((rk_left _ _).trans (P.total_error (M.budget _)))

theorem rmul (i j k l : Fin 3)
    (h : ∀ a, (bit (row i) j a ^^ bit (row i) k a) = (false ^^ bit (row i) l a)) :
    M.R i j * M.R i k = M.R i l := by
  simpa [R] using (M.panel (row i)).prod_sign (row i) j k l false h

theorem cmul (i j k l : Fin 3)
    (h : ∀ a, (bit (col i) j a ^^ bit (col i) k a) = (false ^^ bit (col i) l a)) :
    M.C j i * M.C k i = M.C l i := by
  simpa [C] using (M.panel (col i)).prod_sign (col i) j k l false h

theorem cmul_last : M.C 0 2 * M.C 1 2 = - M.C 2 2 := by
  simpa [C] using (M.panel (col 2)).prod_sign (col 2) 0 1 2 true (by decide)

end Reader

end Fifteen
end
