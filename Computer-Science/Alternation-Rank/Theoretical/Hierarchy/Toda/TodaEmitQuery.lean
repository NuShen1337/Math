import Theoretical.Hierarchy.Toda.TodaEmitPrefix
import Theoretical.Hierarchy.Toda.TodaRewire
import Theoretical.Hierarchy.Toda.TodaWord

namespace NPOracle.TodaExistential.Emit

open BitEmit Quantifiers ThresholdEncoding BinaryResidue

variable {A : Type} {s bits : A → List Bool} {I : A → Word.Instance}

theorem matrix_leaf {X : A → Type} (addr : (a : A) → X a → Nat)
    (hm : Writes s (fun a => encodeFormula (I a).body)) :
    Leaf s addr (fun a => (I a).qs) (fun a => (I a).form.renameInputs) := by
  intro B t u hu f hf
  obtain ⟨g,hg,e⟩ := hf
  refine (Rewire.writer hg (hm.pull u hu)).eq fun v => ?_
  have run := Rewire.run_code (g v) Fin.val (I (u v)).body []
  rw [code_fin,List.append_nil,Rewire.run,List.append_nil] at run
  change Rewire.run (g v) .tag (encodeFormula (I (u v)).body) =
    code (addr (u v)) ((I (u v)).form.renameInputs (f v))
  rw [run,Word.Instance.form,code_rename,code_rename]
  congr 1
  funext i
  have he := e v ((Word.order (I (u v)).qs).index.symm i)
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem Ready.query {n : A → Nat} {Y : A → Type} {b : (a : A) → Numbering (Y a)}
    {C : (a : A) → Network (Fin (n a)) (Y a)}
    (h : Ready s (fun _ => Fin.val) n b C) (hn : Counts s n) (hy : Sized s b) :
    Writes s (fun a => (C a).query (b a)) := by
  have body : Formula s (fun _ => Fin.val) (fun a => (C a).formula (b a)) := by
    apply (h.check.both h.output).rename (fun a => ((Numbering.fin (n a)).join (b a)).index)
    intro a j
    cases j <;> rfl
  have size := (hn.add hy).unary
  simp only [Formula,code_fin] at body
  simp only [Network.query,encodeParityCircuit,Network.circuit,GridTiling.formula_circuit_code]
  exact size.append (((Writes.fixed _ (unary 1)).append size).append body)

theorem read_prefix {q : Quantifiers} {k : Nat} (h : (coinOrder q).width ≤ k) (r : Transcript k) :
    read q (List.ofFn r) 0 = readSeed q (padCoinPrefix h r) := by
  apply congrArg (decodeSeed q)
  funext i
  simp only [Nat.zero_add,List.getElem?_ofFn,dite_eq_left (((coinOrder q).index i).isLt.trans_le h),
    Option.getD_some]
  rfl

/-- A single timed generator emits the actual query on every padded tape. -/
theorem prefix_writer {k : A → Nat} {r : (a : A) → Transcript (k a)}
    (hs : Shape s (fun a => (I a).qs)) (hm : Writes s (fun a => encodeFormula (I a).body))
    (hr : Writes s (fun a => List.ofFn (r a))) (hk : ∀ a, (coinOrder (I a).qs).width ≤ k a) :
    Writes s (fun a => prefixQuery (I a).qs (I a).form (padCoinPrefix (hk a) (r a))) := by
  let n := fun a => witnessWidth (I a).qs
  let addr := fun a => @Fin.val (n a)
  obtain ⟨hw,hy,_⟩ := hs.resources
  have lin : Linear s addr (fun a => @id (Fin (n a))) :=
    ⟨_,Counts.constant _ 0,fun a i => (Nat.zero_add i.val).symm⟩
  have built := hs.build id (Writes.input s) hr (Counts.constant _ 0) (matrix_leaf addr hm)
  refine ((Built.run built hw lin).query hw hy).eq fun a => ?_
  unfold prefixQuery matrixNetwork
  simp only [id_eq,read_prefix (hk a)]
  rfl

theorem Shape.header {q : A → Quantifiers} (h : Shape s q) :
    Writes s (fun a => Word.header (q a)) := by
  induction h with
  | done => exact Writes.fixed _ []
  | ex hn _ ih => exact (Writes.fixed _ [false]).append (hn.unary.append ih)
  | all hn _ ih => exact (Writes.fixed _ [true]).append (hn.unary.append ih)

end NPOracle.TodaExistential.Emit
