import B2MarkedRanks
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

def bodyCode (o l π γ κ K J A D X Y Z n x y w a f : Nat) : SharpBoundedFormula :=
  (sharpBSub a n).and ((sharpBMap f n κ).and
    ((readCode n γ κ A D w a f).and ((matchCode π X o n x a).and
      ((matchCode π X l n y a).and (rankCode n κ K Y Z J a f)))))

theorem bodyCode.sat (s : Nat → V.obj) (o l π γ κ K J A D X Y Z n x y w a f : Nat)
    (px : s X = twiceUnion V (s π)) (ky : s Y = twiceUnion V (s K))
    (kz : s Z = twiceUnion V (s Y)) (wm : V.Map (s w) (s n) (s γ)) :
    (bodyCode o l π γ κ K J A D X Y Z n x y w a f).sat V s ↔
      V.sub (s a) (s n) ∧ V.Map (s f) (s n) (s κ) ∧
      readLetters V (s A) (s D) (s w) (s a) (s f) ∧
      matchWindow V (s π) (s o) (s n) (s x) (s a) ∧
      matchWindow V (s π) (s l) (s n) (s y) (s a) ∧
      rankWindow V (s J) (s K) (s n) (s a) (s f) := by
  unfold bodyCode
  simp only [SharpBoundedFormula.sat_and,sharp_bmap_sat]
  refine and_congr Iff.rfl (and_congr_right ?_)
  intro m
  rw [readCode.sat _ _ _ _ _ _ _ _ _ wm m,matchCode.sat _ _ _ _ _ _ _ px,
    matchCode.sat _ _ _ _ _ _ _ px,rankCode.sat _ _ _ _ _ _ _ _ _ ky kz m]

def levelCode (ω o l π γ κ K J A D X Y Z C F n x y w : Nat) : SharpBoundedFormula :=
  (SharpBoundedFormula.mem n ω).and ((sharpBSub x n).and ((sharpBSub y n).and
    ((sharpBMap w n γ).and (.someMem C (.someMem (F+1)
      (bodyCode (o+2) (l+2) (π+2) (γ+2) (κ+2) (K+2) (J+2) (A+2) (D+2)
        (X+2) (Y+2) (Z+2) (n+2) (x+2) (y+2) (w+2) 1 0))))))

theorem levelCode.sat (s : Nat → V.obj) (ω o l π γ κ K J A D X Y Z C F n x y w : Nat)
    (px : s X = twiceUnion V (s π)) (ky : s Y = twiceUnion V (s K))
    (kz : s Z = twiceUnion V (s Y))
    (cw : ∀ j, V.mem j (s ω) → ∀ b, V.sub b j → V.mem b (s C))
    (fw : ∀ j, V.mem j (s ω) → ∀ f, V.Map f j (s κ) → V.mem f (s F)) :
    (levelCode ω o l π γ κ K J A D X Y Z C F n x y w).sat V s ↔
      atLevelOn V (s ω) (s o) (s l) (s π) (s γ) (s κ) (s K) (s J) (s A) (s D)
        (s n) (s x) (s y) (s w) := by
  unfold atLevelOn levelCode
  simp only [SharpBoundedFormula.sat_and,sharp_bmap_sat,SharpBoundedFormula.sat_someMem]
  refine and_congr_right fun nw => and_congr Iff.rfl (and_congr Iff.rfl (and_congr_right ?_))
  intro wm
  have e a f := bodyCode.sat (V := V) (push f (push a s)) (o+2) (l+2) (π+2) (γ+2)
    (κ+2) (K+2) (J+2) (A+2) (D+2) (X+2) (Y+2) (Z+2) (n+2) (x+2) (y+2) (w+2) 1 0 px ky kz wm
  constructor
  · rintro ⟨a,_,f,_,v⟩
    exact ⟨a,f,(e a f).mp v⟩
  rintro ⟨a,f,b⟩
  exact ⟨a,cw _ nw a b.1,f,fw _ nw f b.2.1,(e a f).mpr b⟩


end IU13B2.Dyadic.InternalTree.Loom
