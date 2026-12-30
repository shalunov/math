import B2RelativeTraceTransfer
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


variable {S₀ : returnData V}

theorem ownedBridge.congruence
    (a : ownedBridge V X A k w S₀)
    (p : upperPath V D X j δ W) (c : chartLists V D)
    (ed : V.mem η δ) (x : widthGuard V X V.omega η)
    (u : V.mem A X) (v : stageLevel V X η A)
    (r : subtreeRoster V X S₀.I S₀.K S₀.E L) :
    traceCongruence V L S₀.F := by
  intro t₁ t₂ m n eq t₃ o
  have d := c.moved p.target p.arrow
  have b := a.short
  have h := a.unary
  obtain ⟨f,s₁,D₁,B₁,rfl,m₁,y₁,e₁,v₁,k₁,f₁⟩ := r.entry m
  obtain ⟨g,s₂,D₂,B₂,rfl,m₂,y₂,e₂,v₂,k₂,f₂⟩ := r.entry n
  obtain ⟨t,s₃,D₃,B₃,rfl,m₃,y₃,e₃,v₃,k₃,f₃⟩ := r.entry o
  obtain ⟨i,i₀,i₁,j',j₀,j₁,z,z₀,z₁,b₁,b₂,back⟩ :=
    p.localTransport c _ ed x _ u v _ a.core.domain
      _ (h.inDomain e₁).1 _ m₁ ⟨k₁,d.mapRange m₁ f₁⟩
      _ (h.inDomain e₂).1 _ m₂ ⟨k₂,d.mapRange m₂ f₂⟩
      _ (h.inDomain e₃).1 _ m₃ ⟨k₃,d.mapRange m₃ f₃⟩
  have i' : V.mem (V.ordered i s₁) S₀.L :=
    (b.classes.2 _ i₀ _ y₁).mpr ⟨_,_,e₁,v₁,k₁,i₁⟩
  have j'' : V.mem (V.ordered j' s₂) S₀.L :=
    (b.classes.2 _ j₀ _ y₂).mpr ⟨_,_,e₂,v₂,k₂,j₁⟩
  have z' : V.mem (V.ordered z s₃) S₀.L :=
    (b.classes.2 _ z₀ _ y₃).mpr ⟨_,_,e₃,v₃,k₃,z₁⟩
  have same : V.app S₀.q (V.ordered i s₁) = V.app S₀.q (V.ordered j' s₂) := by
    apply V.laws.ext
    intro y
    have localEq (w : V.mem y S₀.B) : V.mem y (V.app S₀.q (V.ordered i s₁)) ↔
        V.mem y (V.app S₀.q (V.ordered j' s₂)) := by
      obtain ⟨o',z'',rfl⟩ := b.onto _ w
      obtain ⟨fn,s,C,B,rfl,m₀,s'₀,e₀,v₀,k₀,q⟩ := b.classes.entry z''
      obtain ⟨r',rx,rr,w₁,w₂⟩ := back _ (h.inDomain e₀).1 k₀ _ m₀ q
      have db := rr.map p.target
      rw [← b.rule z'' i',← b.rule z'' j'',← w₁.read db q f₁ i₁ s s₁ S₀.F,
        ← w₂.read db q f₂ j₁ s s₂ S₀.F]
      exact eq _ ((r.2 _ rx _ s'₀).mpr ⟨_,_,e₀,v₀,k₀,db⟩)
    exact ⟨fun l => (localEq (a.core.target _ (b.map.2 _ i').1 _ l)).mp l,
      fun l => (localEq (a.core.target _ (b.map.2 _ j'').1 _ l)).mpr l⟩
  rw [b₁.read f₁ i₁ f₃ z₁ s₁ s₃ S₀.F,b₂.read f₂ j₁ f₃ z₁ s₂ s₃ S₀.F,
    b.rule i' z',b.rule j'' z',same]

end IU13B2.Dyadic.InternalTree.Loom
