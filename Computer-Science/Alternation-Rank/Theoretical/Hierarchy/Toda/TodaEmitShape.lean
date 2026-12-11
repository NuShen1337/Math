import Theoretical.Hierarchy.Toda.TodaUniformModel
import Theoretical.Hierarchy.Toda.TodaEmitLayer

namespace NPOracle.TodaExistential.Emit

open BitEmit Network Quantifiers ParityIsolation

variable {A B : Type} {s : A → List Bool} {t : B → List Bool} {n : A → Nat}
  {q : A → Quantifiers} {X I : A → Type} {addr : (a : A) → X a → Nat}
  {x : (a : A) → Wires (X a) (n a)}

theorem Shape.pull (h : Shape s q) (u : B → A) (hu : Writes t (fun v => s (u v))) :
    Shape t (fun v => q (u v)) := by
  induction h with
  | done => exact .done
  | ex hn _ ih => exact .ex (hn.pull u hu) ih
  | all hn _ ih => exact .all (hn.pull u hu) ih

theorem Shape.resources (h : Shape s q) :
    Counts s (fun a => witnessWidth (q a)) ∧ Sized s (fun a => auxOrder (q a)) ∧
    Counts s (fun a => (coinOrder (q a)).width) := by
  induction h with
  | done => exact ⟨Counts.constant s 0, Counts.constant s 0, Counts.constant s 0⟩
  | ex hn _ ih =>
    obtain ⟨hw,hy,hc⟩ := ih
    exact ⟨next_count hn hw, hy.ex hn,
      (((Counts.constant s 2).mul (rounds_count hn)).mul hc).add ((Counts.constant s 2).mul (coin_count hn))⟩
  | all hn _ ih =>
    obtain ⟨hw,hy,hc⟩ := ih
    have one := Counts.constant s 1
    exact ⟨arity one (next_count hn (arity one hw)), (hy.neg.ex hn).neg,
      (((Counts.constant s 2).mul (rounds_count hn)).mul hc).add ((Counts.constant s 2).mul (coin_count hn))⟩

theorem Linear.pull (h : Linear s addr x) (u : B → A) (hu : Writes t (fun v => s (u v))) :
    Linear t (fun v => addr (u v)) (fun v => x (u v)) := by
  obtain ⟨_,hc,e⟩ := h
  exact ⟨_,hc.pull u hu,fun v => e (u v)⟩

theorem Routes.empty : Routes s addr (fun _ => Numbering.empty) (fun _ => Empty.elim) :=
  ⟨fun _ _ => 0, fun _ _ _ _ _ _ => Counts.constant _ 0, fun _ i => i.elim⟩

theorem Routes.cons {b : (a : A) → Numbering (I a)} {f : (a : A) → I a → X a}
    (hn : Counts s n) (hx : Linear s addr x) (hf : Routes s addr b f) :
    Routes s addr (fun a => (Numbering.fin (n a)).join (b a)) (fun a => Sum.elim (x a) (f a)) := by
  obtain ⟨k,hk,ek⟩ := hx
  obtain ⟨g,hg,eg⟩ := hf
  refine ⟨fun a i => if i < n a then k a + i else g a (i - n a), ?_, ?_⟩
  · intro D d u hu i hi
    have m := hn.pull u hu
    refine (Writes.branch (hi.lt m) ((hk.pull u hu).add hi) (hg u hu _ (hi.sub m))).eq ?_
    intro v
    simp only [decide_eq_true_eq]
    split <;> rfl
  · intro a j
    cases j with
    | inl j =>
      change (if j.val < n a then k a + j.val else _) = addr a (x a j)
      rw [ite_eq_left j.isLt, ek]
    | inr j =>
      let l := ((b a).index j).val
      change (if n a + l < n a then _ else g a (n a + l - n a)) = addr a (f a j)
      rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,eg]

def samples (n : Nat) (q : Quantifiers) (bits : List Bool) (off : Nat) : AmplifiedSeed (Seed q) n :=
  fun i => read q bits (off + (coinOrder q).width * i.val)

def splitOff (n : Nat) (q : Quantifiers) (off : Nat) :=
  off + 2 * rounds n * (coinOrder q).width

theorem read_ex (n : Nat) (q : Quantifiers) (bits : List Bool) (off : Nat) :
    read (.existsBits n q) bits off =
      (samples n q bits off, twoTapes n bits (splitOff n q off)) := by
  apply Prod.ext
  · funext i
    apply congrArg (decodeSeed q)
    funext j
    apply congrArg (fun k : Nat => bits[k]?.getD false)
    change off + (((coinOrder q).index j).val + (coinOrder q).width * i.val) =
      off + (coinOrder q).width * i.val + ((coinOrder q).index j).val
    omega
  · simp only [read, decodeSeed, twoTapes, readTape]
    congr 1
    · congr 1
      funext j
      apply congrArg (fun k : Nat => bits[k]?.getD false)
      change off + (2 * rounds n * (coinOrder q).width +
        (((Numbering.coins n).index j).val + (Numbering.coins n).width * 0)) =
          splitOff n q off + ((Numbering.coins n).index j).val
      simp [splitOff,Nat.add_assoc]
    · congr 1
      funext j
      apply congrArg (fun k : Nat => bits[k]?.getD false)
      change off + (2 * rounds n * (coinOrder q).width +
        (((Numbering.coins n).index j).val + (Numbering.coins n).width * 1)) =
          splitOff n q off + (Numbering.coins n).width + ((Numbering.coins n).index j).val
      unfold splitOff
      rw [Nat.mul_one]
      omega

theorem read_all (n : Nat) (q : Quantifiers) (bits : List Bool) (off : Nat) :
    read (.forallBits n q) bits off =
      (samples n q bits off, twoTapes n bits (splitOff n q off)) :=
  read_ex n q bits off

end NPOracle.TodaExistential.Emit
