import B2BoundedEntry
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

def linkCode (o γ T X Y Z x y u v : Nat) : SharpBoundedFormula :=
  .someMem o (.someMem (o+1)
    ((sharpBMap (u+2) 1 (γ+2)).and ((sharpBMap (v+2) 0 (γ+2)).and
      ((entryCode (T+2) (X+2) (Y+2) (Z+2) (x+2) (y+2) 1 (u+2)).and
        ((entryCode (T+2) (X+2) (Y+2) (Z+2) (x+2) (y+2) 0 (v+2)).and
          ((SharpBoundedFormula.mem 1 0).and (sharpBSub (u+2) (v+2))))))))

theorem linkCode.sat (s : Nat → V.obj) (o γ T X Y Z x y u v : Nat)
    (l : s X = twiceUnion V (s T)) (m : s Y = twiceUnion V (s X))
    (k : s Z = twiceUnion V (s Y)) :
    (linkCode o γ T X Y Z x y u v).sat V s ↔ linkedAt V (s o) (s γ) (s T) (s x) (s y) (s u) (s v) := by
  unfold linkCode
  rw [SharpBoundedFormula.sat_someMem]
  unfold linkedAt
  apply exists_congr
  intro i
  rw [SharpBoundedFormula.sat_someMem,← exists_and_left]
  apply exists_congr
  intro j
  rw [SharpBoundedFormula.sat_and,sharp_bmap_sat,
    SharpBoundedFormula.sat_and,sharp_bmap_sat,SharpBoundedFormula.sat_and]
  rw [entryCode.sat (V := V) (push j (push i s)) (T+2) (X+2) (Y+2) (Z+2) (x+2) (y+2) _ _ l m k,SharpBoundedFormula.sat_and,
    entryCode.sat (V := V) (push j (push i s)) (T+2) (X+2) (Y+2) (Z+2) (x+2) (y+2) _ _ l m k,SharpBoundedFormula.sat_and]
  rfl


end IU13B2.Dyadic.InternalTree.Loom
