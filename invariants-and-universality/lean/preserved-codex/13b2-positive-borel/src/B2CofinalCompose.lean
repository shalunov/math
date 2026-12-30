import B2CofinalTwo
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.replaceRow (i : fiberIndex V I K f a D)
    (k : fiberIndex V I K f b C) (e : fiberChange V f a b D C u) (m : V.Map g₀ C X) :
    ∃ g, V.Map g D X ∧ fiberValue V p g a = fiberValue V p g₀ b ∧
      ∀ x, V.mem x D → V.app g x = V.app g₀ (V.app u x) := by
  obtain ⟨g,n,v⟩ := transportGraph.total m e.1
  have t : ∀ x, V.mem x D → V.app g x = V.app g₀ (V.app u x) := fun x h =>
    map_at n ((v _ _).mpr ⟨_,(e.1.2 _ h).2,(m.2 _ (e.1.2 _ h).1).2⟩)
  exact ⟨_,n,c₀.reindex i k e n m t,t⟩

include c₀ in
theorem fiberModel.pairBack (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (s' : V.Map g₂ D X)
    (eq : ∀ y, V.mem y D → V.app g₂ y = V.pair (V.app g₀ y) (V.app g₁ y))
    (hit : V.mem x (fiberValue V p g₂ a)) :
    x = fiberValue V p g₀ a ∨ x = fiberValue V p g₁ a := by
  obtain ⟨b,C,g,k,d,rfl⟩ := c₀.pull (c₀.target _ (c₀.value i s') _ hit)
  obtain ⟨t,L,u,v,r,w,y⟩ := c₀.joint i k
  obtain ⟨a',ma,ea,ra⟩ := c₀.replaceRow r i w m
  obtain ⟨b',mb,eb,rb⟩ := c₀.replaceRow r i w n
  obtain ⟨c',mc,ec,rc⟩ := c₀.replaceRow r i w s'
  obtain ⟨g',mg,eg,_⟩ := c₀.replaceRow r k y d
  rw [← ec,← eg] at hit
  rw [← eg,← ea,← eb]
  obtain ⟨R,z,h,j₀⟩ := (c₀.memHit r mg mc).mp hit
  refine c₀.fork r mg ma mb ⟨_,z,h,fun x l => (j₀ _ l).trans ?_⟩
  dsimp only
  rw [rc _ l,eq _ (w.1.2 _ l).1,ra _ l,rb _ l]
  exact V.laws.pair_spec _ _ _


end IU13B2.Dyadic.InternalTree.Loom
