import Theoretical.Machines.BitOracle.BitOracleReplace
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.BitOracleReplace

open Turing StateTransition Polynomial

private theorem polynomial_monotone (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b order
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp order) (hq order)
  | monomial n c =>
    intro a b order
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _)

private theorem bound_ordinary (M : Source) (l : M.base.Λ) :
    StackRunSize.pushBound (M.base.m l) ≤ pushBound M := by
  let _ := M.base.ΛFin
  apply le_trans _ (le_max_left _ _)
  unfold StackRunSize.machineBound
  exact Finset.le_sup (f := fun j => StackRunSize.pushBound (M.base.m j)) (Finset.mem_univ l)

private theorem bound_resume (M : Source) (l : M.base.Λ) (bit : Bool) :
    StackRunSize.pushBound (M.resume l bit) ≤ pushBound M := by
  let _ := M.base.ΛFin
  have top : max (StackRunSize.pushBound (M.resume l false)) (StackRunSize.pushBound (M.resume l true)) ≤
      Finset.univ.sup (fun l : M.base.Λ => max (StackRunSize.pushBound (M.resume l false))
        (StackRunSize.pushBound (M.resume l true))) :=
    Finset.le_sup (f := fun l : M.base.Λ => max (StackRunSize.pushBound (M.resume l false))
      (StackRunSize.pushBound (M.resume l true))) (Finset.mem_univ l)
  refine le_trans ?_ (le_trans top (le_max_right _ _))
  cases bit
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem source_step_length {M : Source} {answer : List Bool → Bool} {a b : M.base.Cfg}
    (step : M.step answer a = some b) (k : M.base.K) :
    (b.stk k).length ≤ (a.stk k).length+pushBound M := by
  let _ := M.base.kDecidableEq
  obtain ⟨tag,r,t⟩ := a
  cases tag with
  | none => cases step
  | some l =>
    cases ask : M.calls l with
    | false =>
      change (if M.calls l then _ else (some (TM2.stepAux (M.base.m l) r t) : Option M.base.Cfg)) = some b at step
      simp only [ask,Bool.false_eq_true,↓reduceIte] at step
      obtain rfl := Option.some.inj step
      exact (StackRunSize.aux_length (M.base.m l) r t k).trans (Nat.add_le_add_left (bound_ordinary M l) _)
    | true =>
      let bit := answer ((t M.queryStack).map M.queryAlphabet)
      have h : (some (TM2.stepAux (M.resume l bit) r t) : Option M.base.Cfg) = some b := by
        simpa only [BitOracleTime.Machine.step,ask,↓reduceIte,bit] using step
      obtain rfl := Option.some.inj h
      exact (StackRunSize.aux_length (M.resume l bit) r t k).trans (Nat.add_le_add_left (bound_resume M l bit) _)

theorem replay_via {M : Source} {Q : Query} {δ : Cfg M Q → Option (Cfg M Q)}
    {language : List Bool → Prop} {q : Polynomial Nat}
    (simulate : ∀ {a b : M.base.Cfg}, M.step (BitOracleTime.characteristic language) a = some b →
      Segment δ (mainImage M Q a) (mainImage M Q b) ((stepClock q).eval (a.stk M.queryStack).length))
    (capacity n : Nat) {a b : M.base.Cfg}
    (room : ∀ k, (a.stk k).length+n*pushBound M ≤ capacity)
    (run : (flip bind (M.step (BitOracleTime.characteristic language)))^[n] (some a) = some b) :
    Segment δ (mainImage M Q a) (mainImage M Q b) (n*(stepClock q).eval capacity) := by
  let src := M.step (BitOracleTime.characteristic language)
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := Option.some.inj run
    exact ⟨⟨⟨0,rfl⟩,Nat.zero_le _⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run
    change (flip bind src)^[n] (src a) = some b at run
    cases eq : src a with
    | none =>
      have empty : (flip bind src)^[n] (none : Option M.base.Cfg) = none :=
        Function.iterate_fixed (f := flip bind src) rfl n
      rw [eq,empty] at run
      cases run
    | some next =>
      rw [eq] at run
      have grows k := source_step_length eq k
      have still (k : M.base.K) : (next.stk k).length+n*pushBound M ≤ capacity := by
        have bound := room k
        have localBound := grows k
        rw [Nat.succ_mul] at bound
        omega
      have length : (a.stk M.queryStack).length ≤ capacity := (Nat.le_add_right _ _).trans (room M.queryStack)
      have oneRun := Segment.extend (simulate eq)
        (polynomial_monotone (stepClock q) length)
      have both := Segment.join oneRun (ih still run)
      have time (d : Nat) : d+n*d = (n+1)*d := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact time _ ▸ both

theorem start (M : Source) (Q : Query) (input : List (M.base.Γ M.base.k₀)) :
    mainImage M Q (initList M.base input) = initList (machine M Q).toFinTM2 input := by
  refine congrArg (TM2.Cfg.mk (some (.main M.base.main : Labels M Q))
    (.inl M.base.initialState : Register M Q)) ?_
  apply StackPhaseLink.place_agrees _ main_inj
  · intro k
    by_cases e : k = M.base.k₀
    · subst k
      exact (BitMachineCompose.init_at (machine M Q).toFinTM2 input).trans (BitMachineCompose.init_at M.base input).symm
    · have other : (Sum.inl k : Slot M Q) ≠ .inl M.base.k₀ := fun h => e (Sum.inl.inj h)
      exact (BitMachineCompose.init_else (machine M Q).toFinTM2 input other).trans
        (BitMachineCompose.init_else M.base input e).symm
  · intro j miss
    cases j with
    | inl k => exact False.elim (miss ⟨k,rfl⟩)
    | inr _ => exact BitMachineCompose.init_else (machine M Q).toFinTM2 input Sum.inr_ne_inl

noncomputable def finish (M : Source) (Q : Query) (c : M.base.Cfg) : Cfg M Q :=
  ⟨none,(mainImage M Q c).var,(mainImage M Q c).stk⟩

theorem finish_step (M : Source) (Q : Query) (oracle : List Bool → List Bool)
    (c : M.base.Cfg) (halt : c.l = none) :
    (machine M Q).step oracle (mainImage M Q c) = some (finish M Q c) := by
  have label : (mainImage M Q c).l = some .finish := by
    simp only [mainImage,StackPhaseLink.image,halt,Option.elim_none,mainPhase]
  rw [ordinary (l := .finish) label rfl]
  change TM2.step (instructions M Q) (mainImage M Q c) = _
  obtain ⟨l,r,t⟩ := c
  rw [show l = none from halt]
  rfl

/-- Each adaptive query of the original Boolean-oracle machine is
answered by a clocked, reusable value-oracle subroutine. The total
polynomial includes every copy, subroutine step, and continuation. -/
theorem replace {M : Source} {Q : Query} {oracle f : List Bool → List Bool}
    {language : List Bool → Prop} {p q : Polynomial Nat} (subroutine : QueryComputes Q oracle language q)
    (source : BitOracleTime.ComputesIn M language p f) : BitValueOracleTime.FPWith oracle f := by
  refine ⟨machine M Q,totalClock p q (pushBound M), fun raw => ?_⟩
  obtain ⟨c,⟨run⟩,stop,output⟩ := source raw
  let input := raw.map M.inputAlphabet.symm
  let n := p.eval raw.length
  let capacity := raw.length + n*pushBound M
  have room (k : M.base.K) : ((initList M.base input).stk k).length+run.steps*pushBound M ≤ capacity := by
    have initial : ((initList M.base input).stk k).length ≤ raw.length := by
      by_cases e : k = M.base.k₀
      · subst k
        rw [BitMachineCompose.init_at]
        simp [input]
      · rw [BitMachineCompose.init_else _ _ e]
        exact Nat.zero_le _
    exact Nat.add_le_add initial (Nat.mul_le_mul_right _ run.steps_le_m)
  have copy := replay_via (M := M) (Q := Q) (q := q) (language := language)
    (δ := (machine M Q).step oracle) (simulate_step subroutine) capacity run.steps room run.evals_in_steps
  have halted := follow copy (one (finish_step M Q oracle c stop))
  have cap_eq : (queryCapacity p (pushBound M)).eval raw.length = capacity := by
    simp only [queryCapacity,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C,n,capacity]
  have cost : run.steps*(stepClock q).eval capacity+1 ≤ (totalClock p q (pushBound M)).eval raw.length := by
    simp only [totalClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_C,cap_eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ run.steps_le_m) _
  refine ⟨finish M Q c, ?_, rfl, ?_⟩
  · exact start M Q input ▸ widen halted cost
  · have tapes : (finish M Q c).stk (.inl M.base.k₁) = c.stk M.base.k₁ :=
      StackPhaseLink.place_here (mainPhase M Q) main_inj (fun _ => []) c.stk M.base.k₁
    change ((finish M Q c).stk (.inl M.base.k₁)).map M.outputAlphabet = f raw
    rw [tapes]
    exact output

end NPOracle.BitOracleReplace
