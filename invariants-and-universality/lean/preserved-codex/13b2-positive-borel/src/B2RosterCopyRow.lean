import B2RosterCopyCollect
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)


include c₀ in
theorem fiberModel.lowLabel : V.sub I B :=
  fun _ n => c₀.base.target _ (c₀.base.arrow.1.2 _ c₀.base.small).1 _ (c₀.base.cover _ n)

include c₀ in
theorem fiberModel.reads (b : returnCut V A k ℓ j I K E F W p B f L q)
    (ax : V.mem A X) (r : fiberConstants V X T K p j)
    (h : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (z : V.atPair y x (fiberValue V p g₀ a)) : V.mem g₀ X ∧ readsRow V j y x g₀ a := by
  have t := c₀.highRead b.classes b.included (c₀.ambient _ ax) b.span r h m
  have u := c₀.highRow h.sub m
  refine ⟨u,_,_,(r.1.2 _ u).2,z,t,?_⟩
  have law : relativeTicket V (fun _ s => ∀ i a, V.atPair (s 0) i a →
      ∀ k b, V.atPair (s 0) k b → i = k → a = b) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
  have e := (innerEmbedding.ofFull (c₀.elementary r) c₀.ambient c₀.target).read law
    (V.env g₀) (fun _ => u)
  intro b v
  refine e.mp ?_ _ _ v _ _ t rfl
  intro i' a' l k b' w eq
  subst k
  exact (map_at m l).symm.trans (map_at m w)

end IU13B2.Dyadic.InternalTree.Loom
