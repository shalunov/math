import B2FixedTreeNode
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


theorem fixedExtendsForm :
    ActualAttemptExtends V x y ↔
    ∃ n a, x = V.ordered n a ∧ ∃ p g, a = V.ordered p g ∧
    ∃ m b, y = V.ordered m b ∧ ∃ q h, b = V.ordered q h ∧
    V.mem m n ∧ V.sub q p ∧
      ∀ i σ, V.atPair h i σ → ∀ j τ, V.atPair g j τ → i = j → V.sub σ τ := by
  constructor
  · rintro ⟨n,p,g,m,q,h,a,b,t,u,v,d,l,r,s⟩
    refine ⟨n,a,t,p,g,u,m,b,v,q,h,d,l,r,?_⟩
    rintro i σ k j τ w rfl
    exact s _ _ _ k w
  rintro ⟨n,a,t,p,g,u,m,b,v,q,h,d,l,r,s⟩
  exact ⟨n,p,g,m,q,h,a,b,t,u,v,d,l,r,fun _ _ _ e f => s _ _ e _ _ f rfl⟩

theorem fixedExtendsTicket (V : ZFCModel.{0}) (x y : Nat) :
    relativeTicket V (fun _ s => ActualAttemptExtends V (s x) (s y)) := by
  simp_rw [fixedExtendsForm]
  apply relativeTicket.unpair
  apply relativeTicket.unpair
  apply relativeTicket.unpair
  apply relativeTicket.unpair
  repeat first | apply relativeTicket.eachEdge | apply relativeTicket.both |
    apply relativeTicket.mem | apply relativeTicket.eq | apply relativeTicket.sub |
    apply relativeTicket.imp


end IU13B2.Dyadic.InternalTree.Loom
