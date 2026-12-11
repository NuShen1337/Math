import Paper.EmptyBisection
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Machines.BitOracle.BitMachineCompose

namespace NPOracle.EmptyRaw

open Turing BitOracleTime RankBisectionTM ThresholdEncoding

/-- The loader uses the present register value. Every bisection round
enters its next instruction with the register cleared. -/
private def loadedCode : Label → Code
  | .beginRound => .branch Option.isSome
      (.pop (.source .header) (fun _ b => b)
        (.branch (fun b => b.getD false)
          (.push (.source .pending) (fun _ => false)
            (.load (fun _ => some true) (.goto fun _ => .beginRound)))
          (jump .beginRound)))
      (instructions .beginRound)
  | l => instructions l

abbrev loaded : Machine where
  base := { machine with initialState := some true, m := loadedCode }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .query
  queryAlphabet := Equiv.refl Bool
  calls := fun | .ask => true | _ => false
  resume := fun _ bit => .push (.source .selected) (fun _ => bit) (jump .drain)

private def written (c : Cfg) :=
  (c.stk (.source .selected)).length + (c.stk .output).length +
    match c.l with
    | some (.copy .selected) | some (.restore .selected) => (c.stk .saved).length
    | _ => 0

private theorem advance (O : List Bool → Bool) {a b : Cfg} (h : step O a = some b)
    (clear : a.var = none) :
    loaded.step O a = some b ∧ b.var = none ∧
      written b = written a + (loaded.queryAt a).toList.length := by
  obtain ⟨l,r,t⟩ := a
  change r = none at clear
  subst r
  cases l with
  | none => cases h
  | some l =>
    have same : loaded.step O ⟨some l,none,t⟩ = step O ⟨some l,none,t⟩ := by
      cases l <;> try rfl
      simp [Machine.step,loaded,step,TM2.stepAux,jump]
      exact congrArg (fun bits => some (TM2.Cfg.mk (some Label.drain) (none : Option Bool)
        (Function.update t (.source .selected) (O bits :: t (.source .selected)))))
        (List.map_id (t .query))
    refine ⟨same.trans h,?_⟩
    have ask : (loaded.queryAt (⟨some l,none,t⟩ : Cfg)).toList.length =
        if l = .ask then 1 else 0 := by cases l <;> rfl
    rw [ask]
    cases l with
    | copy f =>
      cases e : t (.source f) <;> cases f <;>
        simp [step,machine,instructions,jump,TM2.step,TM2.stepAux,e] at h <;>
        subst b <;> simp [written,Function.update,e]
      omega
    | restore f =>
      cases f <;> cases e : t .saved <;>
        simp [step,machine,instructions,jump,Field.afterCopy,TM2.step,TM2.stepAux,e] at h <;>
        subst b <;> simp [written,Function.update,e]
      omega
    | ask =>
      simp [step] at h
      subst b
      simp [written,Function.update]; omega
    | beginRound =>
      cases e : t (.source .pending) <;>
        simp [step,machine,instructions,jump,TM2.step,TM2.stepAux,e] at h <;>
        subst b <;> simp [written,Function.update]
    | drain =>
      cases e : t .query <;>
        simp [step,machine,instructions,jump,TM2.step,TM2.stepAux,e] at h <;>
        subst b <;> simp [written,Function.update]
    | finish =>
      cases e : t (.source .selected) <;>
        simp [step,machine,instructions,jump,TM2.step,TM2.stepAux,e] at h <;>
        subst b <;> simp [written,Function.update,e]
      omega

private theorem lift_trace {O : List Bool → Bool} {a b : Cfg} {t : Nat}
    {qs : List (List Bool)} (tr : Trace (step O) loaded.queryAt a b t qs)
    (clear : a.var = none) :
    Trace (loaded.step O) loaded.queryAt a b t qs ∧ written b = written a + qs.length := by
  induction tr with
  | refl => exact ⟨.refl _,rfl⟩
  | next h _ ih =>
    obtain ⟨move,clean,count⟩ := advance O h clear
    obtain ⟨tail,eq⟩ := ih clean
    exact ⟨.next move tail,by rw [eq,count,List.length_append,Nat.add_assoc]⟩

def prepare (w : List Bool) := unary (rounds w) ++ (header w).reverse

private def loading (h : List Bool) (m n : Nat) : Cfg :=
  ⟨some .beginRound,some true,fun k => match k with
    | .source .header => unary m ++ h.reverse
    | .source .pending => List.replicate n false
    | _ => []⟩

private theorem load_trace (O : List Bool → Bool) (h : List Bool) (m n : Nat) :
    TraceWithin (loaded.step O) loaded.queryAt (loading h m n) (start h (m+n)) (m+1) [] := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add]
    have one : loaded.step O (loading h 0 n) = some (start h n) := by
      change some (TM2.Cfg.mk (some Label.beginRound) (none : Option Bool)
        (Function.update (loading h 0 n).stk (.source .header) h.reverse)) = _
      apply congrArg some
      refine congrArg (TM2.Cfg.mk _ _) ?_
      funext k
      cases k with | source f => cases f <;> rfl | _ => rfl
    exact trace_single one
  | succ m ih =>
    have one : loaded.step O (loading h (m+1) n) = some (loading h m (n+1)) := by
      change some (TM2.Cfg.mk (some Label.beginRound) (some true)
        (Function.update (Function.update (loading h (m+1) n).stk (.source .header)
          (unary m ++ h.reverse)) (.source .pending) (false :: List.replicate n false))) = _
      apply congrArg some
      refine congrArg (TM2.Cfg.mk _ _) ?_
      funext k
      cases k with | source f => cases f <;> rfl | _ => rfl
    rw [Nat.succ_add,Nat.add_comm (m+1) 1]
    exact (trace_single one).follow (ih (n+1))

theorem prepared (w : List Bool) :
    ∃ c qs, TraceWithin (loaded.step answer) loaded.queryAt
      (initList loaded.base ((prepare w).map loaded.inputAlphabet.symm)) c
      (rounds w + 1 + timeBound (header w) [] (rounds w)) qs ∧
      c.l = none ∧ qs.length = rounds w ∧
      (c.stk .output).length = rounds w ∧
      IsRank (EmptyIndependent.empty (NegativeRaw.D0.width w)) (NegativeRaw.D0.eval w)
        (topSystem _) (readNat (c.stk .output)) := by
  have entry : initList loaded.base ((prepare w).map loaded.inputAlphabet.symm) =
      loading (header w) (rounds w) 0 := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    apply funext
    intro (k : Stack)
    cases k with
    | source f => cases f <;> first | rfl | exact List.map_id (prepare w)
    | _ => rfl
  obtain ⟨run,_,out⟩ := run_bisection answer (header w) (rounds w)
  obtain ⟨qs,t,ht,tr⟩ := TraceWithin.of_run loaded.queryAt run
  obtain ⟨lifted,count⟩ := lift_trace tr rfl
  have first := load_trace answer (header w) (rounds w) 0
  rw [Nat.add_zero] at first
  refine ⟨_,qs,entry.symm ▸ first.follow ⟨t,ht,lifted⟩,rfl,?_,?_,?_⟩
  · simpa [written,final,start,ready,config,inputTapes,searchBits_length] using count.symm
  · rw [out]; exact by simpa using! searchBits_length answer (header w) [] (rounds w)
  · rw [out,searchBits_eval _ _ _ _ (query w)]
    exact (EmptySearch.recover (F := topSystem _) (fun _ _ _ _ _ => trivial) (NegativeRaw.D0.eval w)).2

end NPOracle.EmptyRaw
