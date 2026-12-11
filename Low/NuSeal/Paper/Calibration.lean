module

public import Paper.Reduction
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Paper

open NuSeal

private theorem ceilRoot_spec {a : Nat} (pos : 0 < a) :
    a ≤ (ceilRoot a)^2 ∧ 0 < ceilRoot a ∧ (ceilRoot a)^2 ≤ 4*a := by
  let v := (a-1).sqrt
  have low : v^2 ≤ a-1 := Nat.sqrt_le' _
  have upper : a-1 < (v+1)^2 := Nat.lt_succ_sqrt' _
  have own : v ≤ v^2 := by simpa [pow_two] using Nat.le_mul_self v
  have pred : a-1+1 = a := Nat.sub_add_cancel pos
  rw [ceilRoot, ite_eq_right (Nat.ne_of_gt pos)]
  change a ≤ (v+1)^2 ∧ 0 < v+1 ∧ (v+1)^2 ≤ 4*a
  exact ⟨by omega, by omega, by nlinarith⟩

private theorem dyadic_width {h : Nat} (hh : 4 ≤ h) :
    4 * 2^h ≤ scalarWidth h ∧ scalarWidth h ≤ 2*(2^h)^2 := by
  have linear : 2*h+22 ≤ 2*2^h := by
    induction h, hh using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      omega
  have h16 : 16 ≤ 2^h := by
    calc
      16 = 2^4 := by decide
      _ ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
  unfold scalarWidth
  have upper := Nat.mul_le_mul_left (2^h) linear
  constructor <;> nlinarith

theorem _root_.Solution.scalar_family_gap : ScalarFamilyGap := by
  intro r t z h K q S hh hK dims threshold modulus binary
  let n := 2^h
  let m := scalarWidth h
  let B := ceilRoot (64*m)
  let R := ceilRoot K
  let F := (3*B-1)/(4*R)+1
  change (ExactYes S K → Supported z q B F S) ∧ (GapNo S K → ¬ Supported z q B F S)
  have hn : 0 < n := Nat.two_pow_pos h
  have hm : 4*n ≤ m ∧ m ≤ 2*n^2 := dyadic_width hh
  have bm : 0 < 64*m := by omega
  obtain ⟨bLo, bPos, _⟩ : 64*m ≤ B^2 ∧ 0 < B ∧ B^2 ≤ 4*(64*m) := ceilRoot_spec bm
  obtain ⟨rLo, rPos, rHi⟩ : K ≤ R^2 ∧ 0 < R ∧ R^2 ≤ 4*K := ceilRoot_spec hK
  change r+t ≤ n at dims
  change 4*K ≤ n at threshold
  change 65536*n^2 ≤ q at modulus
  have sqpos : 0 < n^2 := Nat.pow_pos hn
  have bHi : B ≤ 12*n := by
    have s : (64*m-1).sqrt < 12*n := Nat.sqrt_lt'.mpr
      (by nlinarith only [hm.2, Nat.sub_le (64*m) 1, sqpos])
    simp only [B, ceilRoot, ite_eq_right bm.ne']
    omega
  have margin : 16*R ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by nlinarith only [hm.1, rHi.trans threshold, bLo])
  have denom : 0 < 4*R := by omega
  have flo : 3*B ≤ 4*(F*R) := by
    have hlt : 3*B-1 < (4*R)*F := Nat.lt_mul_div_succ _ denom
    rw [mul_assoc,mul_comm R F] at hlt
    omega
  have fhi : 4*(F*R) ≤ 3*B+4*R := calc
    _ = (3*B-1)/(4*R)*(4*R) + 4*R := by dsimp [F]; ring
    _ ≤ (3*B-1)+4*R := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ ≤ _ := by omega
  have fB : F ≤ B := by
    have h1 : F ≤ F*R := by simpa using Nat.mul_le_mul_left F (show 1 ≤ R by omega)
    omega
  have qpos : 0 < q := by omega
  have top : (F+1)*B < q := by
    have h1 := Nat.mul_le_mul (show F+1 ≤ 12*n+1 by omega) bHi
    nlinarith only [h1, modulus, Nat.le_mul_self n, sqpos]
  have bottom : r*B+1 < q := by
    have h1 := Nat.mul_le_mul (show r ≤ n by omega) bHi
    nlinarith only [h1, modulus, Nat.le_mul_self n, sqpos]
  have tall : 4 * R^2 ≤ 32*K := by omega
  obtain ⟨low, high⟩ := Solution.radius_interval (B : ℤ) F R (32*(K : ℤ)) K
    (by positivity) (by exact_mod_cast rPos) (by exact_mod_cast rLo)
    (by exact_mod_cast tall) (by exact_mod_cast margin)
    (by exact_mod_cast flo) (by exact_mod_cast fhi)
  exact Solution.support_gap S q B F K binary (by exact_mod_cast qpos) (by positivity)
    (by positivity) (by exact_mod_cast top) (by exact_mod_cast bottom) low high

end Paper
