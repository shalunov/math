import B2RebaseActual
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



structure pairedLift (V : ZFCModel.{0})
    (η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ' : V.obj) : Prop where
  near : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ
  far : fiberModel V η H σ H' A (V.app e B) X T' (V.app e f) (V.app e I) K Z
    (V.app e P) (V.app e E) (V.app e F) W' p' ℓ'
  side : rebase V N₁ N₂ e A
  carrier : V.mem B N₁
  names : V.mem I N₁
  graph : V.mem f N₁

variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

include y₀ in
theorem pairedLift.index (i : fiberIndex V I K f a D) :
    fiberIndex V (V.app e I) K (V.app e f) (V.app e a) D := by
  have q := y₀.side
  have l := y₀.near.lowSubset i.sub
  have t := q.source _ y₀.names _ i.label
  refine ⟨(q.arrow.mem_iff t y₀.names).mpr i.label,i.sub,?_⟩
  rw [q.eval y₀.graph y₀.near.base.arrow.1 y₀.far.base.arrow.1 l]
  exact (q.arrow.mem_iff t (q.source _ y₀.carrier _ (y₀.near.base.arrow.1.2 _ l).1)).mpr i.hit

include y₀ in
theorem pairedLift.change (i : fiberIndex V I K f a D) (j₁ : fiberIndex V I K f b C)
    (u₁ : fiberChange V f a b D C u) :
    fiberChange V (V.app e f) (V.app e a) (V.app e b) D C u := by
  have q := y₀.side
  have l := y₀.near.lowMap i j₁ u₁.1
  refine ⟨u₁.1,?_⟩
  rw [q.eval y₀.graph y₀.near.base.arrow.1 y₀.far.base.arrow.1 l]
  exact q.arrow.atPair q.source q.target (q.source _ y₀.carrier _
    (y₀.near.base.arrow.1.2 _ l).1) u₁.2

include y₀ in
theorem pairedLift.hit (i : fiberIndex V I K f a D) (C : V.obj → Prop) :
    fiberHit V f a D C ↔ fiberHit V (V.app e f) (V.app e a) D C := by
  have q := y₀.side
  have t := q.source _ y₀.names _ i.label
  have h R (d : V.sub R D) : V.mem (V.app e a) (V.app (V.app e f) R) ↔ V.mem a (V.app f R) := by
    have l := y₀.near.lowSubset (D:=R) (fun _ v => i.sub _ (d _ v))
    rw [q.eval y₀.graph y₀.near.base.arrow.1 y₀.far.base.arrow.1 l]
    exact q.arrow.mem_iff t (q.source _ y₀.carrier _ (y₀.near.base.arrow.1.2 _ l).1)
  exact ⟨fun ⟨R,d,u,m⟩ => ⟨R,d,(h _ d).mpr u,m⟩,fun ⟨R,d,u,m⟩ => ⟨R,d,(h _ d).mp u,m⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
