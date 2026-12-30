import B2OwnIndexCap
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


theorem markTower.graph (h : markTower V κ B F X) (r : V.mem i κ) (v : V.mem a κ)
    (p : ∀ t, V.mem t a → shiftHit V X i t) :
    ∃ f, V.mem f X ∧ V.Map f a X ∧ ∀ t, V.mem t a → ∃ g, shiftGraph V i t (V.app f t) g := by
  obtain ⟨j,U,b,d,u,w,c⟩ := h.collect r v p
  have z : relativeTicket V (fun W s => ∃ t, V.mem t (s 2) ∧ ∃ y, V.mem y W ∧
      s 0 = V.ordered t y ∧ ∃ g, V.mem g W ∧ shiftGraph V (s 1) t y g) := by
    apply relativeTicket.hit
    apply relativeTicket.some
    apply relativeTicket.both
    · apply relativeTicket.pair
    apply relativeTicket.some
    apply shiftGraph.ticket
  obtain ⟨f,x,e⟩ := h.row b d z (push i (fun _ => a)) (by rintro (_|k); exact u; exact w)
  change ∀ q, V.mem q f ↔ V.mem q U ∧ ∃ t, V.mem t a ∧ ∃ y, V.mem y U ∧
      q = V.ordered t y ∧ ∃ g, V.mem g U ∧ shiftGraph V i t y g at e
  have o := ord_mem h.regular.1.1 v
  have m : V.Rel a X f (fun t y => ∃ g, shiftGraph V i t y g) := by
    constructor
    · intro q k
      obtain ⟨_,t,p,y,l,rfl,_⟩ := (e _).mp k
      exact ⟨t,y,p,h.below b d _ l,rfl⟩
    intro t y k _
    constructor
    · intro q
      obtain ⟨_,t',_,y',_,l,g,_,n⟩ := (e _).mp q
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
      exact ⟨g,n⟩
    rintro ⟨g,n⟩
    obtain ⟨y',l,s,f',r',m⟩ := c _ k
    obtain rfl := n.unique m (ord_mem o k)
    exact (e _).mpr ⟨s,t,k,y,l,rfl,f',r',m⟩
  refine ⟨f,x,m.map ?_⟩
  intro t k
  obtain ⟨y,l,g,_,m⟩ := p _ k
  exact ⟨y,l,⟨g,m⟩,fun z _ ⟨_,n⟩ => n.unique m (ord_mem o k)⟩

end IU13B2.Dyadic.InternalTree.Loom
