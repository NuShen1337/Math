module

public import Paper.SecretTable
public import Paper.ScalarSyndrome
import Mathlib.Data.Rat.Floor

@[expose] public section
namespace NuSeal.OriginalScalar
open Finset

abbrev secretSlots := Fin 95
def signedSlot (i : secretSlots) : ℤ := (i.val:ℤ)-47
def cutQ (j : ℤ) : ℚ := ((2*j+1:ℤ):ℚ)/2
def edge (j : ℤ) : ℤ := if 0 ≤ j then secretFloor j.toNat else 999999-(secretFloor (-j-1).toNat:ℤ)
def rawWeight (j : ℤ) : ℕ := ((2:ℚ)^1069 * max 0 ((cdf (cutQ j) 1072).1 -
    (cdf (cutQ (j-1)) 1072).2)).floor.toNat
def lowCount (j : ℤ) : ℕ := (edge j-edge (j-1)-2).toNat
def highCount (j : ℤ) : ℕ := (edge j-edge (j-1)+1).toNat

private theorem edges (j : ℤ) (l : -48 ≤ j) (h : j ≤ 47) :
    let c := cdf (cutQ j) 1072
    (edge j:ℚ)/1000000 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ ((edge j:ℚ)+1)/1000000 := by
  by_cases pos : 0 ≤ j
  · let n := j.toNat
    have cast : (n:ℤ)=j := Int.toNat_of_nonneg pos
    have same : cutQ j = ((2*n+1:ℕ):ℚ)/2 := by dsimp only [cutQ]; rw [← cast]; push_cast; ring
    dsimp only; rw [same]; simpa only [edge,ite_eq_left pos,Int.cast_natCast,Nat.cast_add,Nat.cast_one,n] using
      secret_cdf_cells n (by dsimp only [n]; omega)
  · let n := (-j-1).toNat
    have cast : (n:ℤ) = -j-1 := Int.toNat_of_nonneg (by omega)
    let v : ℚ := ((2*n+1:ℕ):ℚ)/2
    have same : cutQ j = -v := by
      have t : (n:ℚ) = -(j:ℚ)-1 := by exact_mod_cast cast
      dsimp only [v,cutQ]; push_cast; linarith only [t]
    have gt : 0<v := by dsimp only [v]; positivity
    have sym : cdf (-v) 1072 = (1-(cdf v 1072).2,1-(cdf v 1072).1) := by
      simp [cdf,gt.ne',gt,not_lt_of_gt gt]
    have ⟨a,b,c⟩ := secret_cdf_cells n (by dsimp only [n]; omega)
    change _ ≤ (cdf v 1072).1 at a; change (cdf v 1072).1 ≤ (cdf v 1072).2 at b
    change (cdf v 1072).2 ≤ _ at c
    dsimp only; rw [same,sym]; simp only [edge,ite_eq_right pos,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast]
    push_cast at c; change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
    constructor
    · change (999999-(secretFloor n:ℚ))/1000000 ≤ _; linarith only [c]
    · constructor
      · linarith only [b]
      · change _ ≤ (999999-(secretFloor n:ℚ)+1)/1000000; linarith only [a]

set_option exponentiation.threshold 2048 in
theorem bucket_bounds (j : ℤ) (lo : -47 ≤ j) (hi : j ≤ 47) :
    lowCount j * 2^1069 ≤ 1000000*rawWeight j ∧ 1000000*rawWeight j ≤ highCount j*2^1069 := by
  let x := (cdf (cutQ j) 1072).1-(cdf (cutQ (j-1)) 1072).2
  let M : ℚ := 2^1069
  have e := edges j (by omega) hi
  have d := edges (j-1) (by omega) (by omega)
  have val : 0 ≤ M*max 0 x := mul_nonneg (by positivity) (le_max_left ..)
  have fl : (rawWeight j:ℚ) ≤ M*max 0 x ∧ M*max 0 x < (rawWeight j:ℚ)+1 := by
    have f : rawWeight j = ⌊M*max 0 x⌋₊ := rfl
    rw [f]; exact ⟨Nat.floor_le val,Nat.lt_floor_add_one _⟩
  have lower : (edge j:ℚ) - edge (j-1)-1 ≤ 1000000*x := by dsimp only [x]; linarith only [e.1,d.2.2]
  have upper : 1000000*x ≤ (edge j:ℚ)-edge (j-1)+1 := by dsimp only [x]; linarith only [e.2.1,e.2.2,d.1,d.2.1]
  have scale : 1000000 ≤ M := by norm_num [M]
  constructor
  · by_cases small : edge j-edge (j-1)-2 ≤ 0
    · simp [lowCount,Int.toNat_eq_zero.mpr small]
    · have cast : (lowCount j:ℚ) = (edge j:ℚ)-edge (j-1)-2 := by
        dsimp only [lowCount]; rw [← Int.cast_natCast (R := ℚ),Int.toNat_of_nonneg (by omega)]; push_cast; rfl
      have h := mul_le_mul_of_nonneg_left (lower.trans (mul_le_mul_of_nonneg_left (le_max_right 0 x) (by norm_num))) (show 0 ≤ M by positivity)
      have ye : (lowCount j:ℚ)*M ≤ 1000000*rawWeight j := by rw [cast]; nlinarith only [h,fl.2,scale]
      dsimp only [M] at ye; exact_mod_cast ye
  · have cast : (edge j:ℚ)-edge (j-1)+1 ≤ highCount j := by
      exact_mod_cast (Int.self_le_toNat (edge j-edge (j-1)+1))
    have h : 1000000*max 0 x ≤ (highCount j:ℚ) := by
      rcases le_total x 0 with t | t
      · rw [max_eq_left t,mul_zero]; positivity
      · rw [max_eq_right t]; exact upper.trans cast
    have ye : 1000000*(rawWeight j:ℚ) ≤ highCount j*M := by
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ M by positivity),fl.1]
    dsimp only [M] at ye; exact_mod_cast ye

/-- A 95-entry integer sum at coarse precision certifies the entire secret table. -/
theorem coarse_counts :
    (∀ i : secretSlots, highCount (signedSlot i) ≤ 400000) ∧
    500000 ≤ ∑ i : secretSlots, (if signedSlot i=0 then 0 else lowCount (signedSlot i)) ∧
    1024*(∑ i : secretSlots, (if 3 < (signedSlot i).natAbs then highCount (signedSlot i) else 0)) ≤ 1000000 := by
  decide +kernel

end NuSeal.OriginalScalar
