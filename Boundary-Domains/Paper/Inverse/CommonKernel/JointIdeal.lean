import Paper.Inverse.CommonKernel.JointWriter
import Paper.Inverse.CommonKernel.JointReader
import Statement.Inverse.CommonKernel.TerminalSpace

/-! # The weight of the common terminal measures the root rank in axis units -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] {δ : Scale (Square D)}

theorem root_payment (hδ : δ.tr = matrixTr D) (he : D = Fintype.card (Location L)*d)
    {T : Unit → Square D} (ht : IsStarProjection (T ())) :
    (terminal L).fee (fun i => δ.tr (T i)) = ((T ()).rank:ℝ) / d := by
  rw [Terminals.fee,Fintype.sum_unique]
  change (Fintype.card (Location L):ℝ) * δ.tr (T ()) = _
  rw [hδ,matrix_tr ht,show (D:ℝ) = Fintype.card (Location L)*(d:ℝ) by exact_mod_cast he,
    ← mul_div_assoc]
  exact mul_div_mul_left _ _ (by positivity : (Fintype.card (Location L):ℝ) ≠ 0)

variable [Fintype V]

theorem Wiring.ideal_scores (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d) (hd : 0 < d)
    (hn : ((terminal L).bonuses S.design δ).Nonempty) :
    (terminal L).bonuses S.design δ = kernelScores L d := by
  ext y
  constructor
  · rintro ⟨Z,T,hZ,hT,ho,rfl⟩
    obtain ⟨C,X,hx,_,_,hread,_⟩ := S.terminal_ranges hδ he hZ
    have ht : (terminal L).contactsOK S.design Z (fun _ => T ()) :=
      fun _ => ho ()
    obtain ⟨P,hp,hk,hr,_⟩ := hread (T ()) (matrix_proj.mp (hT.proj ())) ht
    exact ⟨X,P,hx,hp,hk,by rw [hr,root_payment hδ he (hT.proj ())]⟩
  · rintro ⟨X,P,hx,hp,hk,rfl⟩
    obtain ⟨_,Z₀,_,hZ₀,_⟩ := hn
    obtain ⟨C,_,_⟩ := S.read hδ he hZ₀
    obtain ⟨Z,hZ,hc⟩ := S.write hδ he hd C hx
    obtain ⟨T,ht,hr,K,hK,hp'⟩ := terminal_from_project Fintype.card_pos (C.lift_length hx) hp
    have hu := matrix_proj.mpr ht
    refine ⟨Z,fun _ => T,hZ,⟨fun _ => hu,fun _ _ h => ?_⟩,
      (hc T).mpr ⟨K,hK,fun j => hp' _ (hk j)⟩,?_⟩
    · exact False.elim h
    · rw [root_payment hδ he hu,hr]

end BoundaryDomains.Common
