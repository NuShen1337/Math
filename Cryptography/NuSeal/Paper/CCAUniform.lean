module

public import Statement.ScalarCCA
public import Paper.Games

@[expose] public section
namespace NuSeal.BatchCCA
open scoped BigOperators
variable {A B : Type} [Fintype A] [Fintype B]

theorem mean_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

@[simp] theorem mean_const [Nonempty A] (c : ℝ) : mean (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

theorem mean_le_const [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : mean f ≤ c :=
  (mean_mono h).trans_eq (mean_const c)

theorem mean_add (f g : A → ℝ) : mean (fun a => f a + g a) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]
theorem mean_sub (f g : A → ℝ) : mean (fun a => f a - g a) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_comm (f : A → B → ℝ) :
    (mean fun a => mean (f a)) = mean fun b => mean fun a => f a b := by
  unfold mean
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem mean_prod (f : A × B → ℝ) :
    mean f = mean fun a => mean fun b => f (a,b) := by
  unfold mean
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, ← mul_assoc]

theorem mean_fst [Nonempty B] (f : A → ℝ) : (mean fun x : A × B => f x.1) = mean f := by
  rw [mean_prod]
  exact mean_congr fun a => mean_const (A := B) (f a)

theorem mean_snd [Nonempty A] (f : B → ℝ) : (mean fun x : A × B => f x.2) = mean f := by
  rw [mean_prod]
  exact mean_const (A := A) (mean f)

theorem mean_equiv (e : A ≃ B) (f : B → ℝ) : (mean fun a => f (e a)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

def exchange {K V : Type} [DecidableEq K] (k : K) : (V × (K → V)) ≃ (V × (K → V)) where
  toFun p := (p.2 k, Function.update p.2 k p.1)
  invFun p := (p.2 k, Function.update p.2 k p.1)
  left_inv := by intro p; ext x <;> simp [Function.update]; split <;> simp_all
  right_inv := by intro p; ext x <;> simp [Function.update]; split <;> simp_all

theorem mean_reveal {K V : Type} [DecidableEq K] [Fintype K] [Fintype V] [Nonempty V]
    (k : K) (f : (K → V) → ℝ) :
    mean f = mean fun v => mean fun u => f (Function.update u k v) := by
  have h := mean_equiv (exchange (V := V) k) (fun p => f p.2)
  rw [mean_prod, mean_prod] at h
  simpa [exchange] using h.symm

theorem mean_eq_bit {n : Nat} (v : Word n) :
    (mean fun x : Word n => indicator (decide (x = v))) = 1 / (2:ℝ)^n := by
  classical
  simp [mean, indicator, card_word]

theorem ind_range (x : Bool) : 0 ≤ indicator x ∧ indicator x ≤ 1 := by
  cases x <;> simp [indicator]

variable {T R : Type} {b τ : Nat} [Fintype T]

def Draw.All (P : R → Prop) : Draw T b τ R → Prop
  | .ret r => P r
  | .row k => ∀ v, (k v).All P
  | .tag k => ∀ v, (k v).All P
  | .header k => ∀ v, (k v).All P

theorem ev_const [Nonempty T] (d : Draw T b τ R) (c : ℝ) : ev (fun _ => c) d = c := by
  induction d <;> simp_all [ev]
theorem ev_add (d : Draw T b τ R) (f g : R → ℝ) :
    ev (fun r => f r + g r) d = ev f d + ev g d := by
  induction d <;> simp_all [ev, mean_add]
theorem ev_sub (d : Draw T b τ R) (f g : R → ℝ) :
    ev (fun r => f r - g r) d = ev f d - ev g d := by
  induction d <;> simp_all [ev, mean_sub]
theorem ev_mono_all {f g : R → ℝ} (d : Draw T b τ R)
    (h : d.All (fun r => f r ≤ g r)) : ev f d ≤ ev g d := by
  induction d with
  | ret => exact h
  | row k ih | tag k ih | header k ih => exact mean_mono (fun v => ih v (h v))
theorem mean_ev (f : A → R → ℝ) (d : Draw T b τ R) :
    (mean fun a => ev (f a) d) = ev (fun r => mean fun a => f a r) d := by
  induction d with
  | ret => rfl
  | row k ih | tag k ih | header k ih =>
    simp only [ev]; rw [mean_comm]; exact mean_congr ih

end NuSeal.BatchCCA
