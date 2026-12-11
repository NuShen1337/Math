import Theoretical.Machines.BitOracle.BitPredicates
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

namespace NPOracle.BitEmit

variable {A : Type} {s : A → List Bool} {m n : A → Nat} {p q : A → Bool}

private theorem odd_factor (u : Nat) (h : u ≠ 0)
    (good : ∀ d : Nat, d ≤ u → d ∣ u → d = 1 ∨ 2 ∣ d) : ∃ k : Nat, 2^k = u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases good u le_rfl (dvd_refl _) with e|even
    · exact ⟨0,e.symm⟩
    obtain ⟨v,rfl⟩ := even
    have lt : v < 2*v := by omega
    obtain ⟨k,hk⟩ := ih v lt (by omega) (fun d hd dvd =>
      good d (hd.trans lt.le) (dvd.trans (dvd_mul_left _ _)))
    exact ⟨k+1,by rw [pow_succ,hk,mul_comm]⟩

private theorem detect (u : Nat) : 2^Nat.clog 2 u = u ↔ 0 < u ∧
    ∀ d : Fin (u+1), u % d.val ≠ 0 ∨ d.val = 1 ∨ d.val % 2 = 0 := by
  constructor
  · intro eq
    refine ⟨eq ▸ Nat.two_pow_pos _,fun d => ?_⟩
    by_cases h : u % d.val = 0
    · have dv : d.val ∣ 2^Nat.clog 2 u := eq.symm ▸ Nat.dvd_of_mod_eq_zero h
      obtain ⟨_|k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
      · exact .inr (.inl e)
      · exact .inr (.inr (Nat.mod_eq_zero_of_dvd (e.symm ▸ pow_dvd_pow 2 (Nat.succ_pos k))))
    · exact .inl h
  · rintro ⟨pos,all⟩
    obtain ⟨k,rfl⟩ := odd_factor u pos.ne' (fun d le hd => by
      have a := all ⟨d,Nat.lt_succ_of_le le⟩
      exact (a.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd hd))).imp_right Nat.dvd_of_mod_eq_zero)
    rw [Nat.clog_pow _ _ (by decide)]

theorem Counts.is_power (hn : Counts s n) :
    Tests s (fun a => decide (2^Nat.clog 2 (n a) = n a)) := by
  let r := fun a => n a+1
  have x := hn.row r
  have d := Counts.column s r
  have check := ((x.mod d).equal (Counts.constant _ 0)).not.or
    ((d.equal (Counts.constant _ 1)).or ((d.mod (Counts.constant _ 2)).equal (Counts.constant _ 0)))
  have all := Tests.every (hn.add (Counts.constant _ 1)) (fun a i =>
    !decide (n a % i.val = 0) || (decide (i.val = 1) || decide (i.val % 2 = 0))) check
  refine (((Counts.constant _ 0).lt hn).and all).same fun a => Bool.eq_iff_iff.mpr ?_
  simp [detect]

private theorem count_powers (u : Nat) :
    (∑ i : Fin u, if decide (2^Nat.clog 2 i.val = i.val) then 1 else 0) = Nat.clog 2 u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    by_cases eq : 2^Nat.clog 2 u = u
    · have h := (Nat.clog_lt_clog_succ_iff (by decide : 1 < 2)).mpr eq
      have e : Nat.clog 2 (u+1) ≤ Nat.clog 2 u + 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ,eq]
        have pos := Nat.two_pow_pos (Nat.clog 2 u)
        omega
      simp only [decide_eq_true eq,ite_true]
      omega
    · simp only [decide_eq_false eq,Bool.false_eq_true,ite_false,Nat.add_zero]
      exact (Nat.clog_eq_clog_succ_iff (by decide : 1 < 2)).mpr eq

theorem Counts.clog (hn : Counts s n) : Counts s (fun a => Nat.clog 2 (n a)) :=
  (hn.filter (fun _ i => decide (2^Nat.clog 2 i.val = i.val))
    (Counts.column s n).is_power).same fun a => count_powers (n a)

private theorem below (u k : Nat) :
    (∑ i : Fin u, if decide (Nat.clog 2 (i.val+1) ≤ k) then 1 else 0) = min u (2^k) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    simp only [decide_eq_true_eq,
      Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    split <;> omega

/-- A generator may emit an exponential-sized unary number when
a separate polynomially writable capacity already bounds it. -/
theorem Counts.binaryPower (hn : Counts s n) (hm : Counts s m) (fit : ∀ a, 2^n a ≤ m a) :
    Counts s (fun a => 2^n a) := by
  have index := ((Counts.column s m).add (Counts.constant _ 1)).clog
  refine (hm.filter (fun a i => decide (Nat.clog 2 (i.val+1) ≤ n a))
    (index.le (hn.row m))).same fun a => ?_
  rw [below,min_eq_right (fit a)]

end NPOracle.BitEmit
