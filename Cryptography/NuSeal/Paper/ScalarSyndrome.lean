module

public import Paper.ScalarHash
public import Statement.ScalarBounds
public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA FiniteLaw
abbrev ScalarMatrix := Fin n → Fin m → ZMod q
abbrev ScalarColumn := Fin m → ZMod q
abbrev ScalarSyndrome := Fin n → ZMod q

def hashColumn (a : ScalarMatrix) (x : ScalarColumn) : ScalarSyndrome := fun i => ∑ j, a i j*x j

private def pow5 (k : ℕ) : ℕ := if zero : k=0 then 1 else
  let t := pow5 (k/2)
  (t*t*(if k%2=0 then 1 else 5))%q
termination_by k
decreasing_by omega

private theorem pow5_eq (k : ℕ) : (pow5 k : ZMod q) = 5^k := by
  rw [pow5]; split
  · rename_i h; subst k; simp
  · rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,pow5_eq (k/2),← pow_two,← pow_mul]
    split
    · rename_i e; rw [Nat.cast_one,mul_one,show k/2*2=k by omega]
    · rename_i e; calc
        _ = (5:ZMod q)^(k/2*2+1) := by rw [pow_succ]; rfl
        _ = _ := congrArg (fun a : ℕ => (5:ZMod q)^a) (by omega)
termination_by k
decreasing_by omega

private theorem prime_modulus : Nat.Prime q := by
  apply lucas_primality q 5
  · rw [← pow5_eq]; decide +kernel
  · intro p hp hd
    rw [show q-1 = 2*163*883*238727 by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h; rw [← pow5_eq]; decide +kernel
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h; rw [← pow5_eq]; decide +kernel
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h; rw [← pow5_eq]; decide +kernel
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h; rw [← pow5_eq]; decide +kernel

set_option maxRecDepth 4096 in
/-- A nonzero coordinate of the difference lets a uniform matrix translate its whole syndrome. -/
theorem syndrome_universal (x z : ScalarColumn) (diff : x ≠ z) :
    (mean fun a : ScalarMatrix => if hashColumn a x = hashColumn a z then (1:ℝ) else 0) =
      1/(Fintype.card ScalarSyndrome:ℝ) := by
  let : Fact (Nat.Prime q) := ⟨prime_modulus⟩
  obtain ⟨j,neq⟩ : ∃ j, x j-z j ≠ 0 := by
    by_contra! all; exact diff (funext fun i => sub_eq_zero.mp (all i))
  let h (a : ScalarMatrix) := hashColumn a x - hashColumn a z
  let f (s : ScalarSyndrome) : ℝ := if s=0 then 1 else 0
  let shift (s : ScalarSyndrome) : ScalarMatrix := fun i k => if k=j then s i/(x j-z j) else 0
  have hs (a : ScalarMatrix) (s : ScalarSyndrome) : h (a+shift s) = h a + s := by
    funext i
    simp only [h,hashColumn,Pi.sub_apply,Pi.add_apply,← Finset.sum_sub_distrib,← mul_sub]
    simp [shift,add_mul,Finset.sum_add_distrib,ite_mul,neq]
  have translate (s : ScalarSyndrome) : (mean fun a => f (h a+s)) = mean fun a => f (h a) := by
    simp_rw [← hs]; exact mean_equiv (Equiv.addRight (shift s)) (fun a => f (h a))
  have each (a : ScalarMatrix) : (mean fun s => f (h a+s)) = mean f := mean_equiv (Equiv.addLeft (h a)) f
  have pair := mean_comm (fun a s => f (h a+s))
  simp_rw [each,translate,mean_const] at pair
  have eqn (a) : (if hashColumn a x = hashColumn a z then (1:ℝ) else 0) = f (h a) := by simp only [f,h,sub_eq_zero]
  simp_rw [eqn]; rw [← pair]; simp only [mean,f,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem collision_iid {Y : Type} [Fintype Y] (p : FiniteLaw Y) (k : ℕ) :
    (∑ x : Fin k → Y, ((p.iid (Fin k)).mass x)^2) = (∑ z,p.mass z^2)^k := by
  change (∑ x : Fin k → Y, (∏ j, p.mass (x j))^2) = _
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (z : Y) => p.mass z^2)]
  simp

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 50000 in
/-- Uniform-matrix hashing of a raw column with maximum one-coordinate mass at most one half. -/
theorem hash_one_column (p : FiniteLaw (ZMod q)) (peak : ∀ z, p.mass z ≤ 1/2) :
    (mean fun a => ((p.iid (Fin m)).push (hashColumn a)).tv uniform) < 1/(4*(2:ℝ)^1044) := by
  have h := universal_hash_sq (p.iid (Fin m)) hashColumn (fun x z neq => (syndrome_universal x z neq).le)
  have one : ∑ z,p.mass z^2 ≤ 1/2 := by
    calc
      _ ≤ ∑ z,p.mass z*(1/2) := Finset.sum_le_sum fun z _ => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (peak z) (p.nonneg z)
      _ = _ := by rw [← Finset.sum_mul,p.total,one_mul]
  have col : (∑ x : ScalarColumn,((p.iid (Fin m)).mass x)^2) ≤ (1/2:ℝ)^m := by
    rw [collision_iid p m]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) one _
  have card : (Fintype.card ScalarSyndrome:ℝ) ≤ (2:ℝ)^37376 := by
    change (((Fintype.card (Fin n → ZMod q)):ℕ):ℝ) ≤ _
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow]
    rw [show n = 2*512 by decide,show 37376 = 73*512 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num [q]) _
  have endpt := h.trans ((mul_le_mul (div_le_div_of_nonneg_right card (by norm_num)) col
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have strict : (2:ℝ)^37376/4*(1/2)^m < (1/(4*(2:ℝ)^1044))^2 := by norm_num [m]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (endpt.trans_lt strict)

end NuSeal.OriginalScalar
