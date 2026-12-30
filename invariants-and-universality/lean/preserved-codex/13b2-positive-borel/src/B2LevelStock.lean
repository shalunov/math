import B2MarkedBody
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

structure levelStock (V : ZFCModel.{0}) (κ γ C F H Y X : V.obj) : Prop where
  bits : ∀ j, V.mem j V.omega → ∀ b, V.sub b j → V.mem b C
  ranks : ∀ j, V.mem j V.omega → ∀ f, V.Map f j κ → V.mem f F
  tapes : ∀ j, V.mem j V.omega → ∀ w, V.Map w j γ → V.mem w H
  right : V.Product C H Y
  left : V.Product C Y X

theorem finite_maps_in_stock (u : sharpLiteralConstructible V B U)
    (p : V.Product V.omega U X)
    (f : ∀ y, V.mem y F ↔ sharpLiteralConstructible V B y ∧ V.sub y X) :
    ∀ j, V.mem j V.omega → ∀ w, V.Map w j U → V.mem w F := by
  intro j z w l
  refine (f w).mpr ⟨sharp_marked_internal_finite_maps V B U j z w l ?_,?_⟩
  · intro i v e
    exact sharp_literal_constructible_transitive V B _ _ u (pair_domain l e).2
  intro a e
  obtain ⟨i,b,rfl⟩ := l.1 _ e
  exact (product_entry p _ _).mpr ⟨V.omega_ord.1 _ z _ b,(l.2 _ b).1⟩

theorem levelStock.make (B : V.obj) (o : V.Ordinal κ) (p : V.Product V.omega κ γ) :
    ∃ C F H Y X, levelStock V κ γ C F H Y X ∧
    sharpLiteralConstructible V B C ∧ sharpLiteralConstructible V B F ∧
    sharpLiteralConstructible V B H ∧ sharpLiteralConstructible V B Y ∧
    sharpLiteralConstructible V B X := by
  have v := sharp_literal_constructible_all_ordinals V B V.omega_ord
  have k := sharp_literal_constructible_all_ordinals V B o
  have g := marked_alphabet B o p
  obtain ⟨C,cc,bc⟩ := sharp_marked_internal_power v
  obtain ⟨F,fc,bf⟩ := sharp_marked_internal_power g
  obtain ⟨W,wc,pw⟩ := sharp_marked_actual_product v g
  obtain ⟨H,hc,bh⟩ := sharp_marked_internal_power wc
  obtain ⟨Y,yc,py⟩ := sharp_marked_actual_product cc hc
  obtain ⟨X,xc,px⟩ := sharp_marked_actual_product cc yc
  refine ⟨C,F,H,Y,X,⟨?_,finite_maps_in_stock k p bf,finite_maps_in_stock g pw bh,py,px⟩,
    cc,fc,hc,yc,xc⟩
  intro j n b s
  exact (bc b).mpr ⟨sharp_marked_ordinal_finite_subsets V B j n b s,
    fun i e => V.omega_ord.1 _ n _ (s _ e)⟩


end IU13B2.Dyadic.InternalTree.Loom
