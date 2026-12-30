import B2BoundedLink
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

def heightCover (V : ZFCModel.{0}) (γ T x y A θ G : V.obj) :=
  ∀ u, V.mem u A → ∀ α, V.mem α θ → V.atPair G u α →
    ∀ v, V.mem v A → linkedAt V V.omega γ T x y u v → ∃ β, V.mem β α ∧ V.atPair G v β

def coverCode (o γ T X Y Z x y A θ G : Nat) : SharpBoundedFormula :=
  .allMem A (.allMem (θ+1) (.imp (sharpBAtPair (G+2) 1 0)
    (.allMem (A+2) (.imp
      (linkCode (o+3) (γ+3) (T+3) (X+3) (Y+3) (Z+3) (x+3) (y+3) 2 0)
      (.someMem 1 (sharpBAtPair (G+4) 1 0))))))

theorem coverCode.sat (s : Nat → V.obj) (o γ T X Y Z x y A θ G : Nat)
    (p : s o = V.omega) (l : s X = twiceUnion V (s T)) (m : s Y = twiceUnion V (s X))
    (k : s Z = twiceUnion V (s Y)) :
    (coverCode o γ T X Y Z x y A θ G).sat V s ↔
      heightCover V (s γ) (s T) (s x) (s y) (s A) (s θ) (s G) := by
  unfold coverCode heightCover
  rw [SharpBoundedFormula.sat]
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  rw [SharpBoundedFormula.sat]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  rw [SharpBoundedFormula.sat,sharp_bat_pair_sat]
  apply imp_congr_right
  intro _
  rw [SharpBoundedFormula.sat]
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro _
  rw [SharpBoundedFormula.sat,
    linkCode.sat (V := V) (push v (push a (push u s))) (o+3) (γ+3) (T+3)
      (X+3) (Y+3) (Z+3) (x+3) (y+3) 2 0 l m k,SharpBoundedFormula.sat_someMem]
  simp only [sharp_bat_pair_sat,push,p]

theorem linkedAt.entries (l : linkedAt V V.omega γ T x y u v) :
    V.mem u (entryBank V T) ∧ V.mem v (entryBank V T) := by
  obtain ⟨_,_,_,_,_,_,k,t,_⟩ := l
  exact ⟨k.bounded,t.bounded⟩


end IU13B2.Dyadic.InternalTree.Loom
