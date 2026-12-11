import Theoretical.Rank.RankBatchModel
import Theoretical.Hierarchy.Advice.UniformSATBatch
import Theoretical.Machines.BitOracle.BitChecks
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

open RawSATBatch BitOracleTime SATQueryCertificate Polynomial

open TodaExistential.Timed

theorem assemble {r k : Nat → Nat} (coins : ∃ p : Polynomial Nat, r = p.eval)
    (slots : ∃ p : Polynomial Nat, k = p.eval)
    (ask : (w : List Bool) → Transcript (r w.length) → Fin (k w.length) → List Bool)
    (finish : (w : List Bool) → Transcript (r w.length) → Transcript (k w.length) → Bool)
    (before : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (r (w x).length)) (i : ∀ x, Fin (k (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Counts s (fun x => (i x).val) →
      Writes s (fun x => ask (w x) (t x) (i x)))
    (after : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (r (w x).length)) (ans : ∀ x, Transcript (k (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Writes s (fun x => List.ofFn (ans x)) →
      Tests s (fun x => finish (w x) (t x) (ans x))) :
    ∃ A, Implements A r k ask finish := by
  obtain ⟨c,rfl⟩ := coins
  obtain ⟨p,rfl⟩ := slots
  let d := fun a : Sample c.eval => p.eval a.1.length
  let src := seed c.eval
  obtain ⟨hw,ht⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun a => List.ofFn a.2)
    (Writes.input src)
  have count : Counts src d := hw.length.eval p
  have each := before (fun z : Rows d => z.1.1) (fun z => z.1.2) (fun z => z.2)
    (hw.row d) (ht.row d) (Counts.column src d)
  obtain ⟨b,hb⟩ := each.length.bound
  let l := b.comp (p+1+(2*X+1+c))
  have bound (w : List Bool) (t : Transcript (c.eval w.length)) (i : Fin (p.eval w.length)) :
      (ask w t i).length ≤ l.eval w.length := by
    let z : Rows d := ⟨⟨w,t⟩,i⟩
    unfold l
    rw [eval_comp]
    refine (hb z).trans (nat_polynomial_eval_monotone b ?_)
    simp only [rowInput,src,seed,z,List.length_append,ThresholdEncoding.unary_length,
      before_input_length,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
    have hi : i.val < p.eval w.length := i.isLt
    omega
  have many := Writes.rows count (fun a i => ThresholdEncoding.unary (ask a.1 a.2 i).length ++
    ask a.1 a.2 i) (each.length.unary.append each)
  have generate : Writes src (fun a => frameWords (List.ofFn (ask a.1 a.2))) := by
    refine (count.unary.append many).eq fun a => ?_
    rw [frameWords,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  obtain ⟨G,hG⟩ := generate
  let Y := Σ w : List Bool, Transcript (c.eval w.length) × Transcript (p.eval w.length)
  let reply := fun z : Y => afterInput z.1 z.2.1 z.2.2
  obtain ⟨word,both⟩ := read_frame (s := reply) (w := Sigma.fst)
    (r := fun z => List.ofFn z.2.1 ++ List.ofFn z.2.2) (Writes.input reply)
  have ahead : Writes reply (fun z => List.ofFn z.2.1) :=
    (both.take (word.length.eval c)).eq fun z => List.take_left' List.length_ofFn
  have back : Writes reply (fun z => List.ofFn z.2.2) :=
    (both.drop (word.length.eval c)).eq fun z => List.drop_left' List.length_ofFn
  obtain ⟨H,hH⟩ := after Sigma.fst (fun z => z.2.1) (fun z => z.2.2) word ahead back
  let sim : UniformTimedSimulator := ⟨c,p,l,ask,finish,G,H,bound,
    fun w t => hG ⟨w,t⟩,fun w t a => hH ⟨w,t,a⟩⟩
  exact ⟨uniformDecision sim,fun _ => rfl,fun _ => ⟨Equiv.refl _,fun _ => ⟨rfl,fun _ => rfl⟩⟩⟩

end NPOracle.RankTruncation
