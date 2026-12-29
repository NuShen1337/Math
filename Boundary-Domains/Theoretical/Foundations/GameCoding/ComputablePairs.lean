import Statement.Foundations.GameCoding.GameGraphCode
import Statement.Foundations.GameCoding.GamePrinting
import Theoretical.Foundations.Oracle.RatRules

/-! # Computability of the directed support tests and both edge orientations -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {H : Games} {e u v s t : A → ℕ}

theorem PrintedGames.rejection (h : PrintedGames H) (he : Run Zero e)
    (hu : Run Zero u) (hv : Run Zero v) (hs : Run Zero s) (ht : Run Zero t) :
    Computes Zero (fun x => H.rejects (e x) (u x) (v x) (s x) (t x)) := by
  have hw := h.weight.comp (he.pair (hu.pair hv))
  exact ((Run.const 0).qlt hw).and (h.bad.comp (he.pair (hu.pair (hv.pair (hs.pair ht)))))

theorem PrintedGames.test (h : PrintedGames H) (he : Run Zero e)
    (hu : Run Zero u) (hv : Run Zero v) :
    Computes Zero (fun x => H.test (e x) (u x) (v x)) := by
  have hn := h.answers.comp he
  have hqu := (hu.nsub (Run.const 1)).ndiv hn
  have hqv := (hv.nsub (Run.const 1)).ndiv hn
  have hau := (hu.nsub (Run.const 1)).nmod hn
  have hav := (hv.nsub (Run.const 1)).nmod hn
  have he₁ := h.rejection he hqv hqv hav hav
  have he₂ := h.rejection he hqu hqv hau hav
  exact ((Run.const 0).nlt hv).and
    (((hu.neqNat (Run.const 0)).and he₁).or
      (((Run.const 0).nlt hu).and ((hqu.neqNat hqv).or he₂)))

theorem PrintedGames.edge (h : PrintedGames H) (he : Run Zero e)
    (hu : Run Zero u) (hv : Run Zero v) :
    Computes Zero (fun x => H.edge (e x) (u x) (v x)) := by
  exact (hu.neqNat hv).not.and ((h.test he hu hv).or (h.test he hv hu))

end BoundaryDomains.Effective
