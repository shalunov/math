import B2ExactMoving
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

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {C D' s' r' b' z' h' l' k' : V.obj}

structure movingPolicy (a : actualAlphabet V δ) (H θ C D X J : V.obj) : Prop where
  family : issuerFamily a H θ C
  states : movingState a H C D
  domain : V.Product δ D X
  legal : ∀ β u z, V.mem β δ → V.mem u D → V.mem z (V.app a.H δ) →
    (V.atPair J (V.ordered β u) z ↔ movingAction a H θ C β u z)

theorem issuerFamily.policy (p : issuerFamily a' H θ C) :
    ∃ D X J, movingPolicy a' H θ C D X J := by
  obtain ⟨D,q⟩ := p.states
  obtain ⟨X,u⟩ := V.cartesian δ D
  obtain ⟨J,z⟩ := V.relate X (V.app a'.H δ)
    (push V.omega (push δ (push H (push θ (V.env C)))))
    (fun s => ∃ β u, s 0 = V.ordered β u ∧
      nextIssuerRecord V (s 2) (s 3) (s 4) (s 5) (s 6) β u (s 1))
    (by repeat first | apply nextIssuerRecord.definable | apply ZFCModel.D.both |
          apply ZFCModel.D.orderedEq | apply ZFCModel.D.some)
  change V.Rel X (V.app a'.H δ) J (fun x y => ∃ β u, x = V.ordered β u ∧
    nextIssuerRecord V V.omega δ H θ C β u y) at z
  refine ⟨D,X,J,p,q,u,?_⟩
  intro b x y l h g
  rw [z.2 _ _ ((u _).mpr ⟨b,x,l,h,rfl⟩) g,← nextIssuerRecord.exact p q h g]
  constructor
  · rintro ⟨a,v,e,c⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact c
  exact fun c => ⟨_,_,rfl,c⟩

theorem movingPolicy.total (p : movingPolicy a' H θ C D X J) :
    ∀ x, a'.ext.mem x (a'.emb.j X) → ∃ z, a'.ext.mem z (a'.emb.j (V.app a'.H δ)) ∧
      a'.ext.atPair (a'.emb.j J) x z := by
  intro x u
  obtain ⟨y,v,rfl⟩ := (a'.emb.members _ _).mp u
  obtain ⟨b,t,w,l,rfl⟩ := (p.domain y).mp v
  obtain ⟨z,g',c⟩ := p.family.choose p.states w l
  exact ⟨a'.emb.j z,(a'.emb.mem _ _).mpr g',(a'.emb.graph _ _ _).mpr
    ((p.legal _ _ _ w l g').mpr c)⟩


end IU13B2.Dyadic.InternalTree.Loom
