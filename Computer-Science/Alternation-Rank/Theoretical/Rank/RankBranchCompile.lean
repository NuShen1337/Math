import Theoretical.Rank.RankBranchEmbed
import Theoretical.Witness.WitnessFromNP

namespace NPOracle.NondeterministicTime.Branch

open Turing StateTransition TodaExistential.Timed Segment ThresholdEncoding BitEmit
  RawSATBatch SATQueryCertificate Polynomial

theorem generator (p : Polynomial Nat) :
    ∃ G : Generator, ∀ x : List Bool,
      G.generate x = unary (p.eval x.length) ++ (fixedInput x).reverse := by
  have w := Writes.input (id : List Bool → List Bool)
  obtain ⟨G,hG⟩ := (w.length.eval p).unary.append ((w.length.unary.append w).map BitEmit.reverse)
  exact ⟨G,hG⟩

noncomputable def restricted (G : Generator) : Verifier :=
  let F := timedGenerator G
  FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet

theorem prepare (G : Generator) (B : Verifier) (x : List Bool) :
    ∃ t : Work (restricted G), Forced (machine (restricted G) B)
      ((machine (restricted G) B).start x)
      (stage (restricted G) B t .guess (G.generate x) []) (G.clock.eval x.length) := by
  let F := timedGenerator G
  obtain ⟨c,run,eq⟩ := FiniteControl.realize F.tm F.inputAlphabet F.outputAlphabet x
    (haltList F.tm ((G.generate x).map F.outputAlphabet.symm)) (F.outputsFun x)
  have halt := congrArg (fun d : F.tm.Cfg => d.l) eq
  have init := congrArg (fun d : F.tm.Cfg => d.var) eq
  refine ⟨c.stk,prefix_run (restricted G) B run halt init _ ?_⟩
  have out := congrArg (fun d : F.tm.Cfg => d.stk F.tm.k₁) eq
  change (FiniteControl.erase c).stk F.tm.k₁ = (haltList F.tm _).stk F.tm.k₁ at out
  rw [BitMachineCompose.halt_at] at out
  apply List.map_injective_iff.mpr (@Subtype.val_injective _ (fun z =>
    Sigma.mk F.tm.k₁ z ∈ FiniteControl.pool F.tm F.inputAlphabet F.outputAlphabet))
  erw [List.map_map]
  exact out

private theorem as_bits (xs : List Bool) {n : Nat} (h : xs.length = n) :
    ∃ y : Transcript n, List.ofFn y = xs := by
  subst n
  exact ⟨xs.get,List.ofFn_get _⟩

/-- A witness verifier becomes a finite branching machine. The reverse
implication also excludes spurious accepting paths after the clock. -/
theorem polynomial_branch {L : List Bool → Prop} (h : InNP L) :
    ∃ (M : Machine) (p : Polynomial Nat), ∀ (x : List Bool) (ticks : Nat),
      p.eval x.length ≤ ticks → (L x ↔ M.acceptsWithin x ticks) := by
  obtain ⟨P,total,rfl⟩ := h
  obtain ⟨G,hG⟩ := generator P.witness
  let A := restricted G
  let B := P.verifier
  let time := G.clock + (P.witness + 1) + ((X+1+X)+1) + (P.clock+1)
  refine ⟨machine A B,time,fun x ticks le => ?_⟩
  obtain ⟨t,pre⟩ := prepare G B x
  rw [hG x] at pre
  simp only [time,eval_add,eval_one,eval_X] at le
  have len : (fixedInput x).length = x.length+1+x.length := by
    simp only [fixedInput,List.length_append,unary_length]
  let s := (fixedInput x).reverse
  constructor
  · rintro ⟨y,hy⟩
    have guess := choose_all A B t s [] (List.ofFn y).reverse
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_ofFn] at guess
    have stored := load A B t (fixedInput x) (List.ofFn y)
    obtain ⟨d,post,halt,yes⟩ := verify_run A B (source A t []) (ticks := P.clock.eval x.length)
      (x := fixedInput x) (y := y) (b := true) hy
    obtain ⟨k,hk,path⟩ := ((pre.reach.then_run guess).then_run stored.reach).then_run post.reach
    exact ⟨d,k,path,hk.trans (by rw [len]; exact le),halt,yes⟩
  · rintro ⟨d,n,path,_,halt,yes⟩
    have started := pre.sound ⟨d,n,path,halt,yes⟩
    obtain ⟨w,hw,r⟩ := only_choices A B t s [] _ started
    rw [List.append_nil] at r
    obtain ⟨y,eq⟩ := as_bits w.reverse (List.length_reverse.trans hw)
    rw [← eq] at r
    have core := (load A B t (fixedInput x) (List.ofFn y)).sound r
    obtain ⟨b,hb⟩ := total x y
    obtain ⟨z,post,done,out⟩ := verify_run A B (source A t []) hb
    have eb := out.symm.trans (Segment.final (M := machine A B) done (post.sound core))
    rw [eb] at hb
    exact ⟨y,hb⟩

end NPOracle.NondeterministicTime.Branch
