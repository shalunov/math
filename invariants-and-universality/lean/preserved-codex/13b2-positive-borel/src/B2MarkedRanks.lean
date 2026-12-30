import B2MarkedWindows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

def readCode (n γ κ A D w a f : Nat) : SharpBoundedFormula :=
  .allMem n (.allMem (γ+1) (.allMem (κ+2) (.imp (sharpBAtPair (w+3) 2 1)
    (.imp (sharpBAtPair (f+3) 2 0)
      (((SharpBoundedFormula.imp (.mem 2 (a+3)) (.mem 1 (A+3))).and
        (.imp (.mem 1 (A+3)) (.mem 2 (a+3)))).and (sharpBAtPair (D+3) 1 0))))))

theorem readCode.sat (s : Nat → V.obj) (n γ κ A D w a f : Nat)
    (m : V.Map (s w) (s n) (s γ)) (l : V.Map (s f) (s n) (s κ)) :
    (readCode n γ κ A D w a f).sat V s ↔ readLetters V (s A) (s D) (s w) (s a) (s f) := by
  simp only [readCode,SharpBoundedFormula.sat,SharpBoundedFormula.sat_and,sharp_bat_pair_sat,push]
  constructor
  · intro h i j u e t
    have y := h i (pair_domain m e).1 j (pair_domain m e).2 u (pair_domain l t).2 e t
    exact ⟨⟨y.1.1,y.1.2⟩,y.2⟩
  intro h i _ j _ u _ e t
  obtain ⟨v,p⟩ := h i j u e t
  exact ⟨⟨v.mp,v.mpr⟩,p⟩

def rankCode (n κ K X Y J a f : Nat) : SharpBoundedFormula :=
  .allMem n (.allMem (n+1)
    (.imp (seenCode (K+2) (X+2) (Y+2) (n+2) (a+2) 1)
    (.imp (seenCode (K+2) (X+2) (Y+2) (n+2) (a+2) 0)
    (.imp (sharpBAtPair (J+2) 1 0)
    (.allMem (κ+2) (.allMem (κ+3) (.imp (sharpBAtPair (f+4) 3 1)
      (.imp (sharpBAtPair (f+4) 2 0) (.mem 0 1)))))))))

theorem rankCode.sat (s : Nat → V.obj) (n κ K X Y J a f : Nat)
    (x₀ : s X = twiceUnion V (s K)) (y₀ : s Y = twiceUnion V (s X))
    (l : V.Map (s f) (s n) (s κ)) :
    (rankCode n κ K X Y J a f).sat V s ↔ rankWindow V (s J) (s K) (s n) (s a) (s f) := by
  simp only [rankCode,SharpBoundedFormula.sat,sharp_bat_pair_sat,push]
  have z i j := seenCode.sat (V := V) (push j (push i s)) (K+2) (X+2) (Y+2) (n+2) (a+2)
  constructor
  · intro h i j u v p q vi vj ij hi hj
    exact h i p j q ((z i j 1 x₀ y₀).mpr vi) ((z i j 0 x₀ y₀).mpr vj) ij
      u (pair_domain l hi).2 v (pair_domain l hj).2 hi hj
  intro h i p j q vi vj ij u _ v _ hi hj
  exact h i j u v p q ((z i j 1 x₀ y₀).mp vi) ((z i j 0 x₀ y₀).mp vj) ij hi hj


end IU13B2.Dyadic.InternalTree.Loom
