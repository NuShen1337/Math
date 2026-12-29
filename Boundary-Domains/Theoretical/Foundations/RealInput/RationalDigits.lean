import Theoretical.Foundations.RealInput.BinaryDigits

/-! # Reduced rational numerators and denominators from a signed fraction -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem gcd_succ : Primrec₂ (fun a b : ℕ => Nat.gcd a (b+1)) := by
  have hd : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have h : PrimrecRel (fun p : ℕ × ℕ => fun k => p.1 % k = 0 ∧ (p.2+1) % k = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd) (.const 0)).and
    (Primrec.eq.comp (Primrec.nat_mod.comp hd Primrec.snd) (.const 0))
  refine (Primrec.nat_findGreatest (Primrec.succ.comp Primrec.snd) h).to₂.of_eq ?_
  intro a b
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.gcd_le_right _ (Nat.succ_pos b),fun _ =>
    ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩,?_⟩
  intro k hk _ he
  have hl := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he.1) (Nat.dvd_of_mod_eq_zero he.2)
  exact hk.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)) hl)

theorem positive_digits (m n : ℕ) :
    let q := (m:ℚ)/((n:ℚ)+1)
    q.num = ((m / m.gcd (n+1):ℕ) : ℤ) ∧ q.den = (n+1) / m.gcd (n+1) := by
  have h : (m:ℚ)/((n:ℚ)+1) = mkRat (m:ℤ) (n+1) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    rfl
  dsimp only
  rw [h,Rat.num_mkRat,Rat.den_mkRat,Int.natAbs_natCast,Nat.gcd_comm,Int.natCast_ediv]
  simp

theorem fraction_digits (a b n : ℕ) :
    ratCode (fraction (a,b,n)) =
      if b ≤ a then
        binary ((a-b) / (a-b).gcd (n+1)) ++ binary 0 ++ binary ((n+1) / (a-b).gcd (n+1))
      else
        binary 0 ++ binary ((b-a) / (b-a).gcd (n+1)) ++ binary ((n+1) / (b-a).gcd (n+1)) := by
  split
  · rename_i h
    have he : fraction (a,b,n) = ((a-b:ℕ):ℚ)/((n:ℚ)+1) := by
      rw [Nat.cast_sub h]
      rfl
    rw [ratCode,he,(positive_digits (a-b) n).1,(positive_digits (a-b) n).2]
    simp only [Int.toNat_natCast,Int.toNat_of_nonpos (neg_nonpos.mpr (Int.natCast_nonneg _))]
  · rename_i h
    have he : fraction (a,b,n) = -(((b-a:ℕ):ℚ)/((n:ℚ)+1)) := by
      rw [Nat.cast_sub (by omega : a ≤ b),← neg_div,neg_sub]
      rfl
    rw [ratCode,he,Rat.neg_num,Rat.neg_den,
      (positive_digits (b-a) n).1,(positive_digits (b-a) n).2,neg_neg]
    simp only [Int.toNat_natCast,Int.toNat_of_nonpos (neg_nonpos.mpr (Int.natCast_nonneg _))]

end BoundaryDomains.RealInput
