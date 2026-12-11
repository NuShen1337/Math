import Theoretical.Hierarchy.Toda.TodaRewireModel
import Theoretical.Hierarchy.Toda.TodaEmit

namespace NPOracle.TodaExistential.Emit.Rewire

open BitEmit ThresholdEncoding

variable (g : Nat → Nat)

private theorem skip_address (n : Nat) (tail : List Bool) :
    run g .skip (unary n ++ tail) = run g .tag tail := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem copy_fanIn (n : Nat) (tail : List Bool) :
    run g .fanIn (unary n ++ tail) = unary n ++ run g .tag tail := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

private theorem sequence {I : Type} (xs : List I) (a b : I → List Bool)
    (h : ∀ i t, run g .tag (a i ++ t) = b i ++ run g .tag t) (tail : List Bool) :
    run g .tag (xs.flatMap a ++ tail) = xs.flatMap b ++ run g .tag tail := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,h,ih,List.append_assoc]

theorem run_code {X : Type} (addr : X → Nat) (p : UnboundedFormula X) (tail : List Bool) :
    run g .tag (code addr p ++ tail) = code (g ∘ addr) p ++ run g .tag tail := by
  induction p generalizing tail with
  | literal b => rfl
  | input x =>
    simp only [code,List.append_assoc]
    change [false,true,false] ++ (unary (g (indexOnes.apply false (unary (addr x) ++ tail)).length) ++
      run g .skip (unary (addr x) ++ tail)) = _
    rw [first_ones,List.length_replicate,skip_address]
    rfl
  | neg p ih =>
    simp only [code,List.append_assoc]
    exact congrArg (List.append [false,true,true]) (ih tail)
  | @all k f ih | @any k f ih =>
    simp only [code,List.append_assoc]
    suffices e : run g .fanIn (unary k ++ ((List.finRange k).flatMap (fun i => code addr (f i)) ++ tail)) =
        unary k ++ ((List.finRange k).flatMap (fun i => code (g ∘ addr) (f i)) ++ run g .tag tail) by
      first | exact congrArg (List.append [true,false,false]) e
            | exact congrArg (List.append [true,false,true]) e
    rw [copy_fanIn,sequence g _ _ _ ih]

private theorem positions (p : Phase) (w : List Bool) :
    run g p w = (List.range w.length).flatMap fun i =>
      emit g ((w.take i).foldl next p) (w[i]?.getD false) (w.drop (i+1)) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    rw [run,ih,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    rfl

variable {A : Type} {s w : A → List Bool}

private theorem flag_writer (hw : Writes s w) (f : Phase → Bool) :
    Tests s (fun a => f ((w a).foldl next .tag)) := by
  have h (v : List Bool) (p : Phase) : (test f).scan p v = [f (v.foldl next p)] := by
    induction v generalizing p with
    | nil => rfl
    | cons b v ih => exact ih (next p b)
  exact (hw.map (stream (test f) false)).eq fun a => h (w a) .tag

theorem writer {g : A → Nat → Nat} (hg : MapIndex s g) (hw : Writes s w) :
    Writes s (fun a => run (g a) .tag (w a)) := by
  simp only [positions]
  apply Writes.loop hw.length
  have i := Counts.index s
  have pre := hw.liftIndex.take i
  have cur := hw.liftIndex.bit i
  have rest := hw.liftIndex.drop (i.add (Counts.constant _ 1))
  have address := hg Prod.fst (Writes.input s).liftIndex _ rest.ones
  have repl := (Writes.fixed _ [false]).append address.unary
  have h := Writes.branch (flag_writer pre (fun p => decide (p = .skip))) (Writes.fixed _ [])
    (Writes.branch (flag_writer pre (fun p => decide (p = .third false true)))
      (Writes.branch cur cur repl) cur)
  exact h.eq fun v => by simp only [emit,decide_eq_true_eq]

end NPOracle.TodaExistential.Emit.Rewire
