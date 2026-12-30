import B2CrossedSides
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

theorem exactProjections.obstruction
    (p : exactProjections V N₀ R γ T U (ι.j γ) (ι.j T) (ι.j U))
    (f : ¬won V R) : sideBlocked ι γ T U := by
  by_cases q : replyWinsOn N₀ (fun x y => ¬ordinalProjection N₀ (ι.j γ) (ι.j T) x y)
  · right
    constructor
    · intro g c
      by_contra u
      apply f
      right
      refine ⟨g,c,?_⟩
      intro x w v
      have z := (c.1.2 _ w).1
      exact u ⟨x,w,fun h => (p.negative _ _ w z).mp h v,(p.positive _ _ w z).mpr v⟩
    intro a m
    by_contra y
    apply no_opposite_avoidance p.covers q
    refine ⟨a,m,?_⟩
    intro t z v
    exact y ⟨t,z,v,fun b=> p.disjoint _ _ (m.1.2 _ z).1 z b v⟩
  left
  intro d d' h h'
  constructor
  · intro g c
    by_contra n
    apply f
    apply winning_padding c h
    intro x u
    by_contra t
    have i := (c.1.2 _ u).1
    have j := (h.1.2 _ u).1
    exact n ⟨x,u,fun v=>t ((p.positive _ _ i j).mp v),(p.negative _ _ i j).mpr t⟩
  intro g c
  by_contra m
  apply q
  apply drop_avoidance h' c
  intro y v w
  exact m ⟨y,v,w,p.disjoint _ _ v (h'.1.2 _ (c.1.2 _ v).1).1 w⟩

end IU13B2.Dyadic.InternalTree.Loom
