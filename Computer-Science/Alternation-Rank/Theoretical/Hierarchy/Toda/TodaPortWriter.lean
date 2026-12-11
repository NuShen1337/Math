import Theoretical.Hierarchy.Toda.TodaFourPortsModel
import Theoretical.Machines.BitOracle.BitWriterIndex
import Theoretical.Hierarchy.Toda.TodaHierarchyModel

namespace NPOracle.TodaExistential.Timed.Ports

open BitEmit ThresholdEncoding

variable {A : Type} {s f g w : A → List Bool}

private theorem split_input (h : Writes s (fun a => f a ++ g a))
    (hl : Counts s (fun a => (f a).length)) : Writes s f ∧ Writes s g :=
  ⟨(h.take hl).eq (fun _ => List.take_left), (h.drop hl).eq (fun _ => List.drop_append_length)⟩

private theorem pairs (h : Writes s w) : Writes s (fun a => (w a).flatMap (fun b => [true,b])) := by
  let n := fun a => (w a).length
  have body : Writes (rowInput s n) (fun v => [true,(w v.1).get v.2]) := by
    refine ((Writes.fixed _ [true]).append ((h.row n).bit (Counts.column s n))).eq fun v => ?_
    simp only [List.getElem?_eq_getElem v.2.isLt,Option.getD_some]
    rfl
  refine (Writes.rows h.length (fun a i => [true,(w a).get i]) body).eq fun a => ?_
  have e : (List.finRange (n a)).map (w a).get = w a := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  exact (List.flatMap_map (f := (w a).get) (g := fun b => [true,b]) (l := List.finRange (n a))).symm.trans
    (congrArg (fun xs => List.flatMap (fun b => [true,b]) xs) e)

theorem packet_writer (h : Writes s w) : Writes s (fun a => packet (w a)) :=
  (pairs (h.map reverse)).append (Writes.fixed _ [false])

theorem generator (p q : Polynomial Nat) :
    ∃ G : SATQueryCertificate.Generator, ∀ w a b c : List Bool,
      a.length = p.eval w.length → b.length = q.eval w.length →
      G.generate (raw w a b c) = pack w a b c := by
  let T := {v : List Bool × List Bool × List Bool × List Bool //
    v.2.1.length = p.eval v.1.length ∧ v.2.2.1.length = q.eval v.1.length}
  let src := fun v : T => raw v.val.1 v.val.2.1 v.val.2.2.1 v.val.2.2.2
  let tail := fun v : T => v.val.2.1 ++ (v.val.2.2.1 ++ v.val.2.2.2)
  have len : Counts src (fun v => v.val.1.length) := by
    refine (Writes.from_function (stream indexOnes false) src).eq fun v => ?_
    unfold src
    rw [raw,fixedInput,List.append_assoc,first_ones]
  have stripped : Writes src (fun v => v.val.1 ++ tail v) := by
    refine (Writes.from_function (stream BitStream.untag false) src).eq fun v => ?_
    unfold src
    rw [raw,fixedInput,List.append_assoc,drop_index]
  obtain ⟨hw,rest⟩ := split_input stripped len
  obtain ⟨ha,rest⟩ := split_input (f := fun v => v.val.2.1)
    (g := fun v => v.val.2.2.1 ++ v.val.2.2.2) rest ((len.eval p).same fun v => v.property.1.symm)
  obtain ⟨hb,hc⟩ := split_input rest ((len.eval q).same fun v => v.property.2.symm)
  obtain ⟨G,hG⟩ := (packet_writer hw).append
    ((packet_writer ha).append ((packet_writer hb).append (packet_writer hc)))
  exact ⟨G,fun w a b c ha hb => hG ⟨(w,a,b,c),ha,hb⟩⟩

theorem packet_length (w : List Bool) : (packet w).length = 2 * w.length + 1 := by
  have h (v : List Bool) : (v.flatMap (fun b => [true,b])).length = 2 * v.length := by
    induction v with
    | nil => rfl
    | cons b v ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp; omega
  rw [packet,List.length_append,h,List.length_reverse]
  rfl

end NPOracle.TodaExistential.Timed.Ports
