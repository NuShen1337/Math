import Theoretical.Inverse.RealWeights.FiniteRealSum
import Theoretical.Foundations.EffectiveGraphs.EdgeRead
import Theoretical.Foundations.OracleValues.ReadCompare
import Theoretical.Foundations.Oracle.BoolSearch

/-! # Enumerating finite certificates for both bit values -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem mask_sum (hm : Measures X W) :
    Measures X (fun v : ℕ × ℕ => segment W (fun i => v.1.testBit i) v.2) := by
  have h : Measures X (fun p : (ℕ × ℕ) × ℕ => chosen W
      (fun i => p.1.1.testBit i) p.2) := mask (hm.comp Run.snd) (Run.fst.left.bit Run.snd)
  exact finite_sum h Run.snd

theorem check_list (hm : Measures X W) (hx : Reads X x) :
    Lists X (fun v : ℕ × ℕ => check W x v.1 v.2) := by
  have ha : Measures X (fun v : ℕ × ℕ => residue W x v.1 v.2) :=
    hx.measure.sub (mask_sum hm)
  have hb := (ha.add ha).add ha
  have hc : Measures X (fun v : ℕ × ℕ => W v.2 + W v.2) := (hm.add hm).comp Run.snd
  have h : Computes X (fun v : ℕ × ℕ => v.1.testBit v.2) := Run.fst.bit Run.snd
  exact (h.lists.and (hc.lt hb)).or (h.not.lists.and (hb.lt hc))

theorem list_prefix (hm : Measures X W) (hx : Reads X x) :
    Lists X (fun v : ℕ × ℕ => ∀ i < v.1+1, check W x v.2 i) := by
  exact ((check_list hm hx).comp (Run.fst.right.pair Run.snd)).all_lt Run.fst.succ

end BoundaryDomains.Digit
