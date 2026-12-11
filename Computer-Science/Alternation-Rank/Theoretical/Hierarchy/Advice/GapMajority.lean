import Theoretical.Hierarchy.Toda.TodaVote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace NPOracle.GapMajority

variable {Ω : Type}

def votes {n : Nat} (out : Ω → Option Bool) (b : Bool) (x : Fin n → Ω) : Nat :=
  ∑ i, if out (x i) = some b then 1 else 0

variable [Fintype Ω]

private theorem second (g : Ω → ℤ) (mean : ∑ z, g z = 0) (n : Nat) :
    (∑ x : Fin n → Ω, (∑ i, g (x i))^2) * (Fintype.card Ω : ℤ) =
      n * (Fintype.card Ω : ℤ)^n * ∑ z, (g z)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step (x : Fin n → Ω) :
        (∑ z, (g z + ∑ i, g (x i))^2) =
          (∑ z, g z ^ 2) + (Fintype.card Ω : ℤ) * (∑ i, g (x i))^2 := by
      simp only [add_sq,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,mean]
      simp
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      step,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_succ]
    rw [add_mul,mul_assoc (Fintype.card Ω : ℤ),ih,pow_succ]
    ring

private theorem variance (v : Ω → ℤ) (bound : ∀ z, v z ^ 2 ≤ 1) :
    (∑ z, ((Fintype.card Ω : ℤ) * v z - ∑ y, v y)^2) ≤ (Fintype.card Ω : ℤ)^3 := by
  have h : ∑ z, v z ^ 2 ≤ (Fintype.card Ω : ℤ) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun z _ => bound z)).trans (by simp)
  have eq : (∑ z, ((Fintype.card Ω : ℤ) * v z - ∑ y, v y)^2) =
      (Fintype.card Ω : ℤ)^2 * (∑ z, v z ^ 2) - Fintype.card Ω * (∑ y, v y)^2 := by
    simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [eq]
  exact (sub_le_self _ (by positivity)).trans
    ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by rw [← pow_succ]))

private theorem int_count (p : Ω → Prop) [DecidablePred p] :
    (eventCount Ω p : ℤ) = ∑ z, if p z then (1 : ℤ) else 0 := by
  classical
  unfold eventCount
  rw [← Finset.sum_filter]
  simp
  congr 1
  ext
  simp

/-- A tie counts as failure, even if all trials abstain. -/
theorem amplify (out : Ω → Option Bool) (truth : Bool) (k : Nat) (pos : 0 < k)
    (gap : Fintype.card Ω + k * eventCount Ω (fun z => out z = some (!truth)) ≤
      k * eventCount Ω (fun z => out z = some truth)) :
    3 * eventCount (Fin (3*k^2) → Ω) (fun x => votes out truth x ≤ votes out (!truth) x) ≤
      Fintype.card (Fin (3*k^2) → Ω) := by
  let n := 3*k^2
  let N : ℤ := Fintype.card Ω
  let v := fun z => (if out z = some truth then (1 : ℤ) else 0) -
    (if out z = some (!truth) then (1 : ℤ) else 0)
  let S := ∑ z, v z
  let g := fun z => N * v z - S
  have hS : N ≤ (k : ℤ) * S := by
    have h : N + k * (eventCount Ω (fun z => out z = some (!truth)) : ℤ) ≤
        k * (eventCount Ω (fun z => out z = some truth) : ℤ) := by unfold N; exact_mod_cast gap
    rw [int_count,int_count] at h
    unfold S v
    rw [Finset.sum_sub_distrib,mul_sub]
    exact le_sub_iff_add_le.mpr h
  have mean : ∑ z, g z = 0 := by
    simp [g,Finset.sum_sub_distrib,← Finset.mul_sum,S,N]
  have var : ∑ z, g z ^ 2 ≤ N^3 :=
    variance v (by intro z; unfold v; split_ifs <;> decide)
  let bad := fun x : Fin n → Ω => votes out truth x ≤ votes out (!truth) x
  have tail (x : Fin n → Ω) :
      (if bad x then (1 : ℤ) else 0) * ((n : ℤ)*N)^2 ≤
        (k : ℤ)^2 * (∑ i, g (x i))^2 := by
    split
    · rename_i hx
      have h : (votes out truth x : ℤ) ≤ votes out (!truth) x := by exact_mod_cast hx
      have t : ∑ i, v (x i) ≤ 0 := by
        unfold v
        rw [Finset.sum_sub_distrib,sub_nonpos]
        simpa [votes] using h
      have low : (n : ℤ)*N ≤ -((k : ℤ) * ∑ i, g (x i)) := by
        simp only [g,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        have nn : 0 ≤ N := by unfold N; positivity
        nlinarith only [mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℤ) n),
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg (α := ℤ) k) nn) t]
      rw [one_mul,← mul_pow,← neg_sq ((k : ℤ) * _)]
      exact pow_le_pow_left₀ (by unfold N; positivity) low 2
    · rw [zero_mul]; positivity
  have all := Finset.sum_le_sum (s := Finset.univ) (fun x _ => tail x)
  rw [← Finset.sum_mul,← int_count,← Finset.mul_sum] at all
  have mom : (∑ x : Fin n → Ω, (∑ i, g (x i))^2) * N ≤ (n : ℤ) * N^n * N^3 := by
    rw [show N = (Fintype.card Ω : ℤ) from rfl,second g mean]
    exact mul_le_mul_of_nonneg_left var (by positivity)
  by_cases hz : Fintype.card Ω = 0
  · have empty : Fintype.card (Fin n → Ω) = 0 := by
      rw [Fintype.card_fun,Fintype.card_fin,hz,zero_pow (by unfold n; positivity)]
    have le : eventCount (Fin n → Ω) bad ≤ Fintype.card (Fin n → Ω) :=
      Finset.card_le_univ _
    change 3 * eventCount (Fin n → Ω) bad ≤ Fintype.card (Fin n → Ω)
    omega
  have nn : 0 < N := by unfold N; positivity
  have eq : (n : ℤ) = 3 * (k : ℤ)^2 := by simp [n]
  have result : 3 * (eventCount (Fin n → Ω) bad : ℤ) ≤ N^n := by
    apply le_of_mul_le_mul_right _ (show 0 < (k : ℤ)^2 * n * N^3 by unfold n; positivity)
    calc
      _ = (eventCount (Fin n → Ω) bad : ℤ) * ((n : ℤ)*N)^2 * N := by rw [eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right all nn.le
      _ = _ := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left mom (sq_nonneg (k : ℤ))
      _ = _ := by ring
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold N at result
  exact_mod_cast result

end NPOracle.GapMajority
