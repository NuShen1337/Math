module

public import Paper.CCACoupling

@[expose] public section
namespace NuSeal.BatchCCA
variable {T C K A PK SK : Type} {b τ q d : Nat}
variable [Fintype T] [Nonempty T] [DecidableEq C] [Fintype K] [Nonempty K] [Fintype A] [Nonempty A]

private noncomputable def realScore (keys : K → PK × SK) (enc : PK → CoreEnc T C b)
    (dec : SK → CoreDec C b) (adv : PK → A → Game T C b τ false q d) (β : Bool) (f : Bool → ℝ) :=
  mean fun w : K => mean fun a : A => mean fun s : Word b =>
    mean fun u : BaseTab T b τ => mean fun t : TagTab b τ =>
      f (realRun (enc (keys w).1) (dec (keys w).2) u t s β (adv (keys w).1 a) none)

private theorem scored (keys : K → PK × SK) (enc : PK → CoreEnc T C b)
    (dec : SK → CoreDec C b) (adv : PK → A → Game T C b τ false q d) (β : Bool)
    (δ : ℝ) (hδ : 0 ≤ δ) (error : ∀ w s, (mean fun t : T => indicator
      (decide (dec (keys w).2 (enc (keys w).1 s t) ≠ some s))) ≤ δ)
    (f : Bool → ℝ) (lo : ∀ x, 0 ≤ f x) (hi : ∀ x, f x ≤ 1) :
    let pub := fun w => (keys w).1
    realScore keys enc dec adv β f ≤ commonEval pub enc adv (fun _ o => f o.1) +
      commonEval pub enc adv hit + loss τ q d δ := by
  dsimp only
  let pub := fun w => (keys w).1
  have localBound (w : K) (a : A) (s : Word b) :
      (mean fun u : BaseTab T b τ => mean fun t : TagTab b τ =>
        f (realRun (enc (pub w)) (dec (keys w).2) u t s β (adv (pub w) a) none)) ≤
      mean fun rt : T =>
        ev (fun o => f o.1) (sim (enc (pub w)) (enc (pub w) s rt) (adv (pub w) a) [] [] none) +
        ev (hit s) (sim (enc (pub w)) (enc (pub w) s rt) (adv (pub w) a) [] [] none) + loss τ q d δ := by
    rw [initial_world s (fun u t => f (realRun (enc (pub w)) (dec (keys w).2) u t s β (adv (pub w) a) none))]
    apply mean_mono; intro rt
    have h := adaptive_bound (enc (pub w)) (dec (keys w).2) s rt β δ hδ (error w) f lo hi
      (adv (pub w) a) .pre [] [] Valid.empty
    have hc : credit s f = (fun o : Out b => f o.1 + hit s o) := rfl
    rw [hc,ev_add] at h
    simpa only [View.ban] using h
  have h := mean_mono (fun w => mean_mono (fun a => mean_mono (localBound w a)))
  simpa only [realScore,commonEval,mean_add,mean_const,pub] using h

theorem _root_.Solution.adaptive_coupling : AdaptiveCoupling := by
  intro T C K A PK SK _ _ _ _ _ _ _ b τ q d keys enc dec adv δ hδ err β
  let pub := fun w => (keys w).1
  have up := scored keys enc dec adv β δ hδ err indicator (fun x => (ind_range x).1) (fun x => (ind_range x).2)
  have dn := scored keys enc dec adv β δ hδ err (fun x => 1-indicator x)
    (fun x => sub_nonneg.mpr (ind_range x).2) (fun x => by linarith [(ind_range x).1])
  have lhs : realScore keys enc dec adv β (fun x => 1-indicator x) = 1-realBranch keys enc dec adv β := by
    simp only [realScore,realBranch,mean_sub,mean_const]
  have rhs : commonEval pub enc adv (fun _ o => 1-indicator o.1) =
      1-commonEval pub enc adv (fun _ o => indicator o.1) := by
    simp only [commonEval,ev_sub,ev_const,mean_sub,mean_const]
  change realScore keys enc dec adv β (fun x => 1-indicator x) ≤ commonEval pub enc adv (fun _ o => 1-indicator o.1) + commonEval pub enc adv hit + loss τ q d δ at dn
  rw [lhs,rhs] at dn
  change realBranch keys enc dec adv β ≤ commonEval pub enc adv (fun _ o => indicator o.1) +
    commonEval pub enc adv hit + loss τ q d δ at up
  change |realBranch keys enc dec adv β - commonEval pub enc adv (fun _ o => indicator o.1)| ≤ _
  simp only [loss,div_eq_mul_inv,one_mul] at up dn ⊢
  apply abs_le.mpr; constructor <;> linarith

theorem fair_bit_advantage (keys : K → PK × SK) (enc : PK → CoreEnc T C b)
    (dec : SK → CoreDec C b) (adv : PK → A → Game T C b τ false q d) :
    |realWin keys enc dec adv - 1/2| = |realBranch keys enc dec adv true - realBranch keys enc dec adv false|/2 := by
  have boolMean (g : Bool → ℝ) : mean g = (g true + g false)/2 := by
    simp [mean,add_comm]
  have neg (x : Bool) : indicator (x == false) = 1-indicator x := by cases x <;> simp [indicator]
  have yes (x : Bool) : indicator (x == true) = indicator x := by cases x <;> rfl
  unfold realWin
  rw [boolMean]
  simp only [neg,yes,mean_sub,mean_const]
  change |(realBranch keys enc dec adv true+(1-realBranch keys enc dec adv false))/2 - 1/2| = _
  rw [show (realBranch keys enc dec adv true+(1-realBranch keys enc dec adv false))/2 - 1/2 =
      (realBranch keys enc dec adv true-realBranch keys enc dec adv false)/2 by ring, abs_div]
  norm_num

theorem _root_.Solution.adaptive_cca2 : AdaptiveCCA2 := by
  intro T C K A PK SK _ _ _ _ _ _ _ b τ q d keys enc dec adv δ hδ err
  let pub := fun w => (keys w).1
  have h₀ := abs_le.mp (Solution.adaptive_coupling keys enc dec adv δ hδ err false)
  have h₁ := abs_le.mp (Solution.adaptive_coupling keys enc dec adv δ hδ err true)
  have hb := Solution.single_batch_reduction pub enc adv
  rw [fair_bit_advantage]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply abs_le.mpr; constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2]

end NuSeal.BatchCCA
