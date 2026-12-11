import Theoretical.CCA2.Games.NativeCCAGameGap
import Theoretical.CCA2.Games.NativeCCAResidualOracle
import MathlibImports

/-! A finite, unconditional bound from two public fields of native CCA2.
The law uses the same uniform complete oracle table and honest encryption as the game. -/
noncomputable section
namespace NuSeal.NativeCCA.PublicFieldBound
open FiniteRealLaw InteractionLazy
variable {n : ℕ} {Tape Core : Type*} [Fintype Tape] [Nonempty Tape]

private abbrev Row (T : Type*) (n : ℕ) := Bundle T (Word n)
private abbrev fields (r : Row Tape n) : Word n × Bool := (r.2.1,r.2.2.1)

private theorem row_mass (z : Word n × Bool) :
    (uniform (Row Tape n)).prob (fun r => fields r = z) = 1/(2*(2:ℝ)^n) := by
  have marg : (uniform (Row Tape n)).map fields = uniform (Word n × Bool) := by
    apply eq_of_expect_eq
    intro f
    rw [expect_map]
    simp only [Row,Bundle,fields,uniform_prod,expect_joint,expect_const]
  rw [← prob_map (uniform (Row Tape n)) fields (fun x => x = z),marg,prob_singleton_weight]
  simp [uniform,Word,one_div,mul_comm]

/-- The distribution of a row at one address remains uniform after another address
has set the target fields. The calculation integrates the complete random function. -/
private theorem other_row (s t : Word n) (hne : s ≠ t) :
    (uniform (Word n → Row Tape n)).prob
      (fun f => fields (f t) = ((f s).2.1,!(f s).2.2.1)) = 1/(2*(2:ℝ)^n) := by
  classical
  let mu := uniform (Row Tape n)
  let F := indicator (fun f : Word n → Row Tape n => fields (f t) = ((f s).2.1,!(f s).2.2.1))
  have h := OrientedSampler.Experiment.independent_resample_coordinate mu t F
  change (uniform (Word n → Row Tape n)).expect F = _
  rw [uniform_pi,← h,expect_comm]
  calc
    _ = (independent (fun _ : Word n => mu)).expect (fun _ => 1/(2*(2:ℝ)^n)) := by
      apply expect_congr
      intro f
      rw [← row_mass (Tape := Tape) ((f s).2.1,!(f s).2.2.1)]
      apply expect_congr
      intro r
      simp only [F,indicator,Function.update_self,Function.update_of_ne hne]
      split <;> rfl
    _ = _ := expect_const _ _

/-- Membership in the finite graph of the two public fields. The fixed set
does not depend on the public key, the random function, or the challenge. -/
def observed (S : Finset (Word n)) (enc : Word n → Tape → Core) (s : Word n) (b : Bool)
    (f : Word n → Row Tape n) : Prop :=
  let c := encrypt enc (oracles f) s b
  ∃ t : S, fields (f t) = (c.confirmation,c.masked)

def acceptance (S : Finset (Word n)) (enc : Word n → Tape → Core) (b : Bool) : ℝ :=
  (uniform (Word n)).expect fun s => (uniform (Word n → Row Tape n)).prob (observed S enc s b)

private theorem mem_mass (S : Finset (Word n)) :
    (uniform (Word n)).prob (fun s => s ∈ S) = S.card / (2:ℝ)^n := by
  classical
  simp [prob,expect,indicator,uniform,Word,div_eq_mul_inv,Finset.sum_ite_mem,mul_comm]

/-- Unconditional honest-field half-gap, uniformly in the core encryption and key. -/
theorem honest_half_gap (S : Finset (Word n)) (enc : Word n → Tape → Core) :
    (S.card:ℝ)/(4*(2:ℝ)^n) ≤ |(acceptance S enc true - acceptance S enc false)/2| := by
  classical
  let U := uniform (Word n → Row Tape n)
  have h0 : (S.card:ℝ)/(2:ℝ)^n ≤ acceptance S enc false := by
    rw [← mem_mass]
    apply expect_mono
    intro s
    by_cases hs : s ∈ S
    · rw [indicator_of_true hs,prob]
      have allRows : indicator (observed S enc s false) = fun _ => (1:ℝ) := by
        funext f
        apply indicator_of_true
        exact ⟨⟨s,hs⟩,by simp [fields,encrypt,oracles]⟩
      rw [allRows,expect_const]
    · rw [indicator_of_false hs]
      exact prob_nonneg _ _
  have h1 : acceptance S enc true ≤ S.card/(2*(2:ℝ)^n) := by
    apply expect_le_const
    intro s
    let matchRow (t : S) (f : Word n → Row Tape n) :=
      fields (f t) = ((f s).2.1,!(f s).2.2.1)
    have he : observed S enc s true = fun f => ∃ t : S, matchRow t f := by
      funext f
      simp only [observed,encrypt,oracles,Bool.true_xor,matchRow]
    rw [he]
    refine (prob_exists_le_sum U matchRow).trans ?_
    calc
      _ ≤ ∑ _ : S, 1/(2*(2:ℝ)^n) := by
        apply Finset.sum_le_sum
        intro t _
        by_cases h : s = t.val
        · subst s
          have emptyEvent : indicator (matchRow t) = fun _ => (0:ℝ) := by
            funext f
            apply indicator_of_false
            intro eq
            have hbit := congrArg Prod.snd eq
            cases hh : (f t.val).2.2.1 <;> simp [hh] at hbit
          rw [prob,emptyEvent,expect_const]
          positivity
        · exact (other_row (Tape := Tape) s t.val h).le
      _ = _ := by simp [div_eq_mul_inv]
  have hsign := neg_le_abs ((acceptance S enc true - acceptance S enc false)/2)
  have hpow : (0:ℝ) < 2^n := by positivity
  field_simp at h0 h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right hsign hpow.le]

/-- At target half-gap eta this many seed rows suffice, simultaneously for every core. -/
theorem rows_for_half_gap {η : ℝ} (hquarter : η ≤ 1/4) :
    ∃ S : Finset (Word n), S.card = ⌈4*(2:ℝ)^n*η⌉₊ ∧
      ∀ enc : Word n → Tape → Core, η ≤ |(acceptance S enc true-acceptance S enc false)/2| := by
  have hp : (0:ℝ) < 2^n := by positivity
  have cap : ⌈4*(2:ℝ)^n*η⌉₊ ≤ (Finset.univ : Finset (Word n)).card := by
    apply Nat.ceil_le.mpr
    simp only [Finset.card_univ,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hquarter hp.le]
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq cap
  refine ⟨S,hS,fun enc => le_trans ?_ (honest_half_gap S enc)⟩
  apply (le_div_iff₀ (by positivity)).mpr
  rw [hS,mul_comm η]
  exact Nat.le_ceil _

end NuSeal.NativeCCA.PublicFieldBound

#print axioms NuSeal.NativeCCA.PublicFieldBound.honest_half_gap
