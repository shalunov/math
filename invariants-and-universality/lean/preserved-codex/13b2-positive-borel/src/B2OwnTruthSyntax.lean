import B2OwnTruthExists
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


def ownedSyntax (V : ZFCModel.{0}) (A n X T U I K f p Y Y' : V.obj) :=
  ∀ a D g t, V.mem a I → V.mem D A → V.sub D K → (∃ z, V.atPair f D z ∧ V.mem a z) →
    V.mem g X → V.Map g D U → V.Map t n T →
    (∀ i, V.mem i n → ∃ h, V.mem h X ∧ V.Map h D X ∧
      (∀ x, V.mem x D → ∃ y z, V.atPair g x y ∧ V.atPair y i z ∧ V.atPair h x z) ∧
      ∃ w z, w = V.ordered h a ∧ V.atPair p w z ∧ V.atPair t i z) →
    ((∃ R S, V.sub R D ∧ V.atPair f R S ∧ V.mem a S ∧
        ∀ x, V.mem x D → (V.mem x R ↔ ∃ y, V.atPair g x y ∧ V.mem y Y)) ↔ V.mem t Y')

include q₀ in
theorem ownedQuotient.truthSyntax
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y') (i : ownedIndex V A S₀ a D) (x : V.mem g₀ X) (m : V.Map g₀ D U) :
    (∃ R S, V.sub R D ∧ V.atPair S₀.f R S ∧ V.mem a S ∧
        ∀ x, V.mem x D → (V.mem x R ↔ ∃ y, V.atPair g₀ x y ∧ V.mem y Y)) ↔
      fiberTruth V S₀.f a D g₀ Y := by
  have o := q₀.bridge.core.graph
  constructor
  · rintro ⟨R,S,r,t,b,w⟩
    refine ⟨R,r,by rwa [map_at o t],?_⟩
    intro x s
    refine (w _ s).trans ⟨?_,fun e => ⟨_,(m.2 _ s).2,e⟩⟩
    rintro ⟨y,c,y'⟩
    exact (map_at m c).symm ▸ y'
  intro h
  obtain ⟨R,d,r,w⟩ := q₀.cell nw u v pair i.dom x m i.sub
  refine ⟨R,_,r,(o.2 _ d).2,(fiberHit.cell r w).mp h,?_⟩
  intro x s
  refine (w _ s).trans ⟨fun e => ⟨_,(m.2 _ s).2,e⟩,?_⟩
  rintro ⟨y,c,y'⟩
  exact (map_at m c).symm ▸ y'

end IU13B2.Dyadic.InternalTree.Loom
