import Statement.Foundations.TapeComposition.StackInterface

/-! # A single finite TM2 program with two disjoint sets of labels -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {M N : FinTM2} (e : N.Γ N.k₀ ≃ M.Γ M.k₁)

def splice : FinTM2 where
  K := Slots M N
  kFin := by
    let _ := M.kFin
    let _ := N.kFin
    infer_instance
  k₀ := .inl M.k₀
  k₁ := (secondPort e).wire N.k₁
  Γ := symbol M N
  Γk₀Fin := M.Γk₀Fin
  Λ := M.Λ ⊕ N.Λ
  main := .inl M.main
  ΛFin := by
    let _ := M.ΛFin
    let _ := N.ΛFin
    infer_instance
  σ := M.σ × N.σ
  initialState := (M.initialState,N.initialState)
  σFin := by
    let _ := M.σFin
    let _ := N.σFin
    infer_instance
  m := Sum.elim (fun a => (firstPort M N).translate (M.m a))
    (fun b => (secondPort e).translate (N.m b))

end BoundaryDomains.FiniteTape
