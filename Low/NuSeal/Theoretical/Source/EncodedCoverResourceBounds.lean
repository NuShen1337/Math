import Theoretical.Source.EncodedCoverPublic
import Theoretical.Source.SupportRegCSPUniform

/-! Numeric resource bounds for every actual public query template. All
coefficients and exponents precede the source circuit and runtime key. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge SupportCNFBridge
open NuSeal.Compiler NuSeal.NandArithmetic

/-- Composition of the genuine descriptor bound with arbitrary polynomial
bounds on source order and encoded data length. -/
theorem publicTemplate_length_of_polynomial_bounds {k V D A t D' C b n : Nat}
    (hV : 0<V) (hDpos : 0<D) (hD : D=D') (hn : 1≤n)
    (horder : V≤C*n^b) (data : List (BitSource k)) (hdata : data.length≤60*n^2)
    (row : Fin (rowCount V D A t)) (col : Fin (colCount V D A t)) :
    (publicTemplate V D A t D' hD data row col).length ≤
      (2*Fintype.card (Mode A D' t)+124+6*t*(C*D'+1))*n^(b+2) := by
  subst D'
  have hp0 : 1≤n^(b+2) := Nat.one_le_pow _ _ hn
  have hp2 : n^2≤n^(b+2) := Nat.pow_le_pow_right hn (by omega)
  have hpb : n^b≤n^(b+2) := Nat.pow_le_pow_right hn (by omega)
  have hvd : V*D+1≤(C*D+1)*n^(b+2) := by
    have h1 := Nat.mul_le_mul_right D horder
    have h2 := Nat.mul_le_mul_left (C*D) hpb
    nlinarith
  have hd : data.length≤60*n^(b+2) :=
    le_trans hdata (Nat.mul_le_mul_left 60 hp2)
  have hc := Nat.mul_le_mul_left (2*Fintype.card (Mode A D t)+4) hp0
  have hds := Nat.mul_le_mul_left 2 hd
  have hvds := Nat.mul_le_mul_left (6*t) hvd
  have hsum := Nat.add_le_add (Nat.add_le_add hc hds) hvds
  apply le_trans (publicTemplate_length V D A t D hV hDpos rfl data row col)
  calc
    2*Fintype.card (Mode A D t)+4+2*data.length+6*t*(V*D+1)
        ≤ (2*Fintype.card (Mode A D t)+4)*n^(b+2)+
          2*(60*n^(b+2))+(6*t)*((C*D+1)*n^(b+2)) := by
      simpa only [Nat.mul_one] using hsum
    _ = (2*Fintype.card (Mode A D t)+124+6*t*(C*D+1))*n^(b+2) := by ring

/-- Entire exact support serialization, including all pins and separators. -/
theorem supportTemplate_length_quadratic {r k : Nat} (f : Circuit (1+r) k) :
    (supportTemplate f).length ≤ 60*(f.gates+f.wires+k+2)^2 := by
  have h1 : 3*f.gates+1+k ≤ 3*(f.gates+f.wires+k+2) := by omega
  have h2 : 6*f.wires+14 ≤ 20*(f.gates+f.wires+k+2) := by omega
  apply le_trans (supportTemplate_length_bound f)
  calc
    (3*f.gates+1+k)*(6*f.wires+14)
      ≤ (3*(f.gates+f.wires+k+2))*(20*(f.gates+f.wires+k+2)) := Nat.mul_le_mul h1 h2
    _ = 60*(f.gates+f.wires+k+2)^2 := by ring

/-- One polynomial bound for every actual public row/column query template,
including every source arity, circuit, key and output coordinate. -/
theorem uniform_publicTemplate_length_polynomial (t : Nat) :
    ∃ C b : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool)
      (row : Fin (rowCount (uniformSourceRegCSP f key).graph.order
        (uniformSourceRegCSP f key).graph.deg (Fintype.card DinurAlpha) t))
      (col : Fin (colCount (uniformSourceRegCSP f key).graph.order
        (uniformSourceRegCSP f key).graph.deg (Fintype.card DinurAlpha) t)),
      (publicTemplate (uniformSourceRegCSP f key).graph.order
        (uniformSourceRegCSP f key).graph.deg (Fintype.card DinurAlpha) t degree
        (uniformSourceRegCSP_degree f key) (supportTemplate f) row col).length ≤
          C*(f.gates+f.wires+k+2)^b := by
  obtain ⟨C,b,hbound⟩ := uniformSourceRegCSP_order_polynomial
  refine ⟨2*Fintype.card (Mode (Fintype.card DinurAlpha) degree t)+124+
    6*t*(C*degree+1), b+2, ?_⟩
  intro r k f key row col
  exact publicTemplate_length_of_polynomial_bounds
    (uniformSourceRegCSP_order_pos f key) (uniformSourceRegCSP f key).graph.deg_pos
    (uniformSourceRegCSP_degree f key) (by omega) (hbound r k f key)
    (supportTemplate f) (supportTemplate_length_quadratic f) row col

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.uniform_publicTemplate_length_polynomial
