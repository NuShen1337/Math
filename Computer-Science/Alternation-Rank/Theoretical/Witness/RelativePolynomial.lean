import Theoretical.Witness.RelativeGateBounds

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

open Polynomial

theorem envelope (p : Polynomial Nat) :
    ∃ d N : Nat, ∀ q ≥ N, p.eval q ≤ (q+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨d,n,hp⟩ := hp
    obtain ⟨e,m,hr⟩ := hr
    refine ⟨max d e + 1,n+m+1,fun q hq => ?_⟩
    have a : p.eval q ≤ (q+1)^(max d e) :=
      (hp q (by omega)).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have b : r.eval q ≤ (q+1)^(max d e) :=
      (hr q (by omega)).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    rw [eval_add,pow_succ]
    exact (Nat.add_le_add a b).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  | monomial d c =>
    refine ⟨d+1,c,fun q hq => ?_⟩
    rw [eval_monomial,pow_succ,Nat.mul_comm c]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left q.le_succ _) (by omega)

namespace Generator

variable (M : Generator) (w : Word) {G : Type} [Encodable G] (lib : Library G)

/-- Charging the whole timeout at each table entry includes unused
entries. Evaluating the entire table still takes polynomially many
register instructions. -/
theorem table_ticks :
    (∑ _ : M.Index w, M.size w) = (M.size w + 1)^3 * M.size w := by
  simp [Index,Fintype.card_prod,pow_succ,Nat.mul_assoc]

theorem polynomial :
    ∃ d N : Nat, ∀ x : Word, N ≤ x.length →
      let p := M.circuit x lib
      let bound := (x.length+1)^d
      (∑ _ : M.Index x, M.size x) ≤ bound ∧
      p.gateCount ≤ bound ∧ p.stages.length ≤ bound ∧ (M.initial x).length ≤ bound ∧
      ∀ t < p.stages.length,
        (p.stage t).layout.width ≤ bound ∧
        (p.stage t).budget (library M.verifier) ≤ bound ∧
        (p.stage t).clock (library M.verifier) ≤ bound := by
  let a : Polynomial Nat := (X+2)^M.degree
  let p := (a+1)^3 * a + (a+a*a) + 1 + M.verifier.clock.comp a
  obtain ⟨d,N,h⟩ := envelope p
  refine ⟨d,N,fun x hx => ?_⟩
  have e := h x.length hx
  have eq : a.eval x.length = M.size x := by simp only [a,size,eval_pow,eval_add,eval_ofNat,eval_X]
  simp only [p,eval_add,eval_mul,eval_pow,eval_one,eval_comp,eq] at e
  have g := M.gate_count x lib
  have b := M.stages x lib
  have w' := M.wires x
  rw [table_ticks]
  refine ⟨by omega,by omega,by omega,by omega,fun t ht => ?_⟩
  obtain ⟨hw,_,hb,hc⟩ := M.stage_bounds x lib t ht
  exact ⟨hw.trans (by omega),hb.trans (by omega),hc.trans (by omega)⟩

end Generator

end NPOracle.OracleDiagonal.Relative.Coherent
