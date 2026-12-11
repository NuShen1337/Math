import Theoretical.Machines.BitOracle.BitTableSearch
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Hierarchy.Advice.BatchSATCertificateModel

namespace NPOracle.BitEmit

open AdaptiveSATBlocks BatchAdvice

variable {A : Type} {s : A → List Bool} {m n : A → Nat}

theorem Writes.blocks (hm : Counts s m) {bits : ∀ a, Transcript (m a + n a)}
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Writes s (fun a => List.ofFn (readPair (bits a)).1) ∧
    Writes s (fun a => List.ofFn (readPair (bits a)).2) := by
  have split (a) : List.ofFn (bits a) =
      List.ofFn (readPair (bits a)).1 ++ List.ofFn (readPair (bits a)).2 := by
    rw [List.ofFn_add]
    rfl
  exact ⟨(hb.take hm).eq fun a => by rw [split a,List.take_left' List.length_ofFn],
    (hb.drop hm).eq fun a => by rw [split a,List.drop_left' List.length_ofFn]⟩

theorem Writes.subrow (hn : Counts s n) {bits : ∀ a, Transcript (m a * n a)}
    (hb : Writes s (fun a => List.ofFn (bits a))) (i : ∀ a, Fin (m a))
    (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => List.ofFn (readTable (bits a) (i a))) := by
  apply Writes.digits hn
  exact Tests.digit (f := fun z : Rows n => bits z.1) (hb.row n)
    (fun z => finProdFinEquiv (i z.1,z.2))
    ((Counts.column s n).add ((hn.row n).mul (hi.row n)))

theorem Counts.bits (hn : Counts s n) (f : ∀ a, Transcript (n a))
    (hf : Tests (rowInput s n) (fun z => f z.1 z.2)) :
    Counts s (fun a => countBits (f a)) :=
  (hn.filter f hf).same fun a => by rw [countBits,List.sum_ofFn]

theorem Tests.allBits (hn : Counts s n) (f : ∀ a, Transcript (n a))
    (hf : Tests (rowInput s n) (fun z => f z.1 z.2)) :
    Tests s (fun a => (List.ofFn (f a)).all id) :=
  (Tests.every hn f hf).same fun a => Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])

theorem Counts.prodLeft {i : ∀ a, Fin (m a * n a)}
    (hi : Counts s (fun a => (i a).val)) (hn : Counts s n) :
    Counts s (fun a => (finProdFinEquiv.symm (i a)).1.val) := hi.div hn

theorem Counts.prodRight {i : ∀ a, Fin (m a * n a)}
    (hi : Counts s (fun a => (i a).val)) (hn : Counts s n) :
    Counts s (fun a => (finProdFinEquiv.symm (i a)).2.val) := hi.mod hn

end NPOracle.BitEmit
