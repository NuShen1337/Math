import Theoretical.Hierarchy.Advice.UniformLowerCircuit
import Theoretical.Hierarchy.Field.ResidueUniformConstraint

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

open BinaryResidue.Uniform (Readable GateRows)

def decode (op x y z : Nat) : Constraint :=
  if op < 2 then pinConstraint z (op == 1)
  else if op < 4 then unaryConstraint x z (if op == 2 then id else not)
  else binaryConstraint x y z (if op == 4 then Bool.and else if op == 5 then Bool.or else Bool.xor)

theorem decode_eq {m : Nat} (g : Gate m) (out : Nat) :
    decode (tag g) (first g) (second g) out = g.constraint out := by
  cases g with
  | literal b => cases b <;> rfl
  | _ => rfl

variable {A : Type} {s : A → List Bool} {n l r o : A → Nat}

private theorem fixed (op : Nat) (hl : Counts s l) (hr : Counts s r) (ho : Counts s o) :
    Readable s (fun a => decode op (l a) (r a) (o a)) := by
  unfold decode
  by_cases h : op < 2
  · simp only [h,ite_true]
    refine ⟨Counts.constant _ 1, fun i => ?_, fun b => by dsimp only [pinConstraint,unaryConstraint,binaryConstraint]; exact Tests.fixed _ _⟩
    simp only [pinConstraint]
    by_cases h : i < 1
    · simp [h]; exact ho
    · simp [h]; exact Counts.constant _ 0
  simp only [h,ite_false]
  by_cases h' : op < 4
  · simp only [h',ite_true]
    refine ⟨Counts.constant _ 2, fun i => ?_, fun b => by dsimp only [pinConstraint,unaryConstraint,binaryConstraint]; exact Tests.fixed _ _⟩
    simp only [unaryConstraint]
    by_cases hi : i < 2
    · simp [hi]
      by_cases hi' : i = 0
      · simp only [hi',ite_true]; exact hl
      · simp only [hi',ite_false]; exact ho
    · simp [hi]; exact Counts.constant _ 0
  simp only [h',ite_false]
  refine ⟨Counts.constant _ 3, fun i => ?_, fun b => by dsimp only [pinConstraint,unaryConstraint,binaryConstraint]; exact Tests.fixed _ _⟩
  simp only [binaryConstraint]
  by_cases hi : i < 3
  · simp [hi]
    by_cases hx : i = 0
    · simp only [hx,ite_true]; exact hl
    simp only [hx,ite_false]
    by_cases hy : i = 1
    · simp only [hy,ite_true]; exact hr
    · simp only [hy,ite_false]; exact ho
  · simp [hi]; exact Counts.constant _ 0

theorem decode_writer {g : ∀ a, Gate (n a)}
    (w : Writes s (fun a => encodeGate (o a) (g a))) :
    Readable s (fun a => (g a).constraint (o a)) := by
  obtain ⟨ht,rest⟩ := Writes.splitUnary (n := fun a => tag (g a))
    (w := fun a => unary (first (g a)) ++ (unary (second (g a)) ++ List.replicate (o a) true)) w
  obtain ⟨hl,rest⟩ := Writes.splitUnary rest
  obtain ⟨hr,ho⟩ := Writes.splitUnary rest
  have cap (a) : tag (g a) ≤ 6 := by
    cases g a <;> simp only [tag] <;> first | omega | split <;> omega
  have branch (B : Type) (u : B → A) (i : Nat) (eq : ∀ b, tag (g (u b)) = i) :
      Readable (fun b => s (u b)) (fun b => (g (u b)).constraint (o (u b))) := by
    simp only [← decode_eq,eq]
    exact fixed i (hl.reindex u) (hr.reindex u) (ho.reindex u)
  constructor
  · exact split_bound ht 6 cap fun B u i _ eq => (branch B u i eq).arity
  · intro j
    exact split_bound ht 6 cap fun B u i _ eq => (branch B u i eq).wire j
  · intro b
    exact split_bound ht 6 cap fun B u i _ eq => (branch B u i eq).valid b

end NPOracle.LocalArithmetization.UniformLower
