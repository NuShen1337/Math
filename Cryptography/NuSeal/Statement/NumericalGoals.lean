module

public import Statement.ScalarLWE

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA

/-- Strict fixed-key, fixed-seed error bound for all legal scalar keys. -/
def Correctness273 : Prop :=
  ∀ (pk : PublicKey) (x : Secret), LegalKey pk x → ∀ s : Word bits,
    (mean fun t : EncryptionTape => indicator (decide (decode x (encrypt pk s t) ≠ some s))) <
      1/(2:ℝ)^273

def ChosenCPA774 : Prop :=
  ∀ {R : Type} [Fintype R] [Nonempty R] (p : CPAPlayer R),
    2*|chosenWin p - 1/2| ≤ 2*|lweReal (chosenTest p) - lweUniform (chosenTest p)| + 774/(2:ℝ)^1044

def ConcreteCCA2 : Prop :=
  ∀ {R : Type} [Fintype R] [Nonempty R] {Q D : Nat} (adv : Adversary R Q D),
    |realWin keygen encrypt decode adv - 1/2| ≤
      2*|lweReal (lweTest adv) - lweUniform (lweTest adv)| + 774/(2:ℝ)^1044 +
      ((Q:ℝ)+D)/(2:ℝ)^256 + Q/(2:ℝ)^273

end NuSeal.OriginalScalar
