import Theoretical.Foundations.Attained.PatternRun

/-! # Truncating three masks to a square number of bits -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {T : Graph} {m n i j p r b d : ℕ}

theorem length_bound (n : ℕ) : length n ≤ 3*n+2 := by
  have h : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  unfold length width
  omega

theorem Mask.shrink {s : ℕ → ℕ → Prop} (h : Mask m n s b) (hm : m ≤ n) :
    Mask m n s (b % (2^(n^2))) := by
  intro i hi j hj
  have hc : Nat.pair i j < n^2 :=
    (Nat.pair_lt_max_add_one_sq i j).trans_le
      (Nat.pow_le_pow_left (by omega : max i j+1 ≤ n) 2)
  simpa only [Nat.testBit_mod_two_pow,hc,decide_true,Bool.true_and] using h i hi j hj

theorem Pattern.shrink (h : Pattern T p r b) :
    let c := 2^((length T.n)^2)
    Pattern T (p%c) (r%c) (b%c) := by
  exact ⟨h.pos.shrink le_rfl,h.neg.shrink le_rfl,
    h.rows.shrink (by unfold length; omega)⟩

theorem short_patterns :
    ∃ p r b : Graph → ℕ, Run Zero p ∧ Run Zero r ∧ Run Zero b ∧
      ∀ T, Pattern T (p T) (r T) (b T) ∧
        p T < 2^((3*T.n+2)^2) ∧ r T < 2^((3*T.n+2)^2) ∧ b T < 2^((3*T.n+2)^2) := by
  obtain ⟨p,r,b,hp,hr,hb,hf⟩ := patterns
  have hq := length_run.comp (Run.id.order : Run Zero Graph.n)
  have hc := (Run.const 2).npow (hq.npow (Run.const 2))
  refine ⟨_,_,_,hp.nmod hc,hr.nmod hc,hb.nmod hc,fun T => ⟨(hf T).shrink,?_⟩⟩
  have hl (m : ℕ) : m % 2^((length T.n)^2) < 2^((3*T.n+2)^2) :=
    (Nat.mod_lt _ (by positivity : 0 < 2^((length T.n)^2))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (length_bound T.n) 2))
  exact ⟨hl _,hl _,hl _⟩

end BoundaryDomains.Attained
