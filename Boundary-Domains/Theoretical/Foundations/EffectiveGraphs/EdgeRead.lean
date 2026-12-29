import Statement.Foundations.EffectiveGraphs.GraphEdge
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Computing the size and individual bits of a graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T : A → Graph} {i j : A → ℕ}

theorem Graph.at_fin {U : Graph} (u v : Fin U.n) :
    U.edge u.val v.val ↔ U.G.Adj u v := by
  exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨u.isLt,v.isLt,h⟩⟩

theorem Graph.edges {U : Graph} {i j : ℕ} (hi : i < U.n) (hj : j < U.n) :
    U.edge i j ↔ U.G.Adj ⟨i,hi⟩ ⟨j,hj⟩ := by
  exact Graph.at_fin (U:=U) ⟨i,hi⟩ ⟨j,hj⟩

theorem Graph.same {U V : Graph} :
    U = V ↔ U.n = V.n ∧ ∀ i < U.n, ∀ j < U.n, (U.edge i j ↔ V.edge i j) := by
  constructor
  · rintro rfl
    simp
  · rcases U with ⟨n,G⟩
    rcases V with ⟨m,H⟩
    rintro ⟨e,h⟩
    change n = m at e
    subst m
    have e' : G = H := by
      ext i j
      exact (Graph.at_fin (U:=⟨n,G⟩) i j).symm.trans
        ((h _ i.isLt _ j.isLt).trans (Graph.at_fin (U:=⟨n,H⟩) i j))
    rw [e']

theorem Run.order (h : Run X T) : Run X (fun a => (T a).n) := by
  have h' : Run X Graph.n := Run.codes.mp Run.id.unpair.left
  exact h'.comp h

theorem Run.bit (hi : Run X i) (hj : Run X j) :
    Computes X (fun a => (i a).testBit (j a)) := by
  apply (((hi.ndiv ((Run.const 2).npow hj)).nmod (.const 2)).neqNat (.const 1)).ext
  intro a
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem Run.fromBits (hi : Run X i) (hj : Run X j) :
    Run X (fun a => Effective.fromBits (i a) (j a)) := by
  apply (Run.decode.comp (hi.npair hj)).ext
  intro a
  change Effective.fromBits (Nat.pair (i a) (j a)).unpair.1
    (Nat.pair (i a) (j a)).unpair.2 = _
  rw [Nat.unpair_pair]

theorem edges_of_bits (n m i j : ℕ) :
    (fromBits n m).edge i j ↔
      i < n ∧ j < n ∧ i ≠ j ∧ (m.testBit (Nat.pair i j) ∨ m.testBit (Nat.pair j i)) := by
  constructor
  · rintro ⟨hi,hj,hne,h⟩
    exact ⟨hi,hj,fun e => hne (Fin.ext e),h⟩
  · rintro ⟨hi,hj,hne,h⟩
    exact ⟨hi,hj,fun e => hne (congrArg Fin.val e),h⟩

theorem reads_edge : Computes X (fun z : Graph × ℕ × ℕ => z.1.edge z.2.1 z.2.2) := by
  apply Computes.codes.mp
  have h1 : Run X (fun z : ℕ => z.unpair.1.unpair.1) := Run.id.unpair.left.unpair.left
  have h2 : Run X (fun z : ℕ => z.unpair.1.unpair.2) := Run.id.unpair.left.unpair.right
  have hi : Run X (fun z : ℕ => z.unpair.2.unpair.1) := Run.id.unpair.right.unpair.left
  have hj : Run X (fun z : ℕ => z.unpair.2.unpair.2) := Run.id.unpair.right.unpair.right
  refine ((hi.nlt h1).and ((hj.nlt h1).and ((hi.neqNat hj).not.and
    ((h2.bit (hi.npair hj)).or (h2.bit (hj.npair hi)))))).ext ?_
  intro z
  exact (edges_of_bits _ _ _ _).symm

theorem Run.edge (h : Run X T) (hi : Run X i) (hj : Run X j) :
    Computes X (fun a => (T a).edge (i a) (j a)) := by
  exact reads_edge.comp (h.pair (hi.pair hj))

end BoundaryDomains.Effective
