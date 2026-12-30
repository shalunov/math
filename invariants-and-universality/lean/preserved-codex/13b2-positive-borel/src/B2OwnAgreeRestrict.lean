import B2OwnAgreeCompare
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


include q₀ in
theorem ownedQuotient.restrict (e : ownedIndex V A S₀ a D)
    (c : ownedIndex V A S₀ a R) (s : V.sub R D)
    (y : V.mem g₀ X) (m : V.Map g₀ D X) (v : ∀ b, V.mem b R → V.mem (V.app g₀ b) A) :
    ∃ r, V.mem r S₀.L ∧ V.app p r = fiberValue V p g₀ a := by
  have idr : requestFormula V (fun _ _ _ _ _ x y => x = y) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.eq _ _ _⟩
  obtain ⟨u,ux,n,h⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level c.dom idr y y y y
    (fun _ z => ⟨_,q₀.sub _ (q₀.bridge.core.source _ c.dom _ z),rfl⟩)
  have um : V.Map u R D := ⟨n.1,fun _ z => ⟨(h _ z) ▸ s _ z,(n.2 _ z).2⟩⟩
  have ua := q₀.lowRow c.dom c.sub ux (fixedMapUp (q₀.bridge.core.source _ e.dom) um)
  have idt : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) → V.atPair (s 1) x x) :=
    relativeTicket.inside _ (relativeTicket.atPair _ _ _ _)
  have t := q₀.inner.read idt (push R (V.env u)) (by rintro (_|_); exact c.dom; exact ua)
  have idu : ∀ x, V.mem x R → V.atPair u x x := by
    intro x z
    exact (congrArg (V.atPair u x) (h _ z)).mpr (n.2 _ z).2
  have req : requestFormula V (fun _ f _ _ _ x z => V.atPair f x z) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.atPair _ _ _ _⟩
  obtain ⟨b,bx,l,r⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level c.dom req y y y y
    (fun _ z => ⟨_,m.2 _ (s _ z)⟩)
  have bm : V.Map b R A := ⟨l.1,fun _ z => ⟨(map_at m (r _ z)) ▸ v _ z,(l.2 _ z).2⟩⟩
  refine ⟨_,q₀.lowRep c (q₀.lowRow c.dom c.sub bx bm) bm,
    q₀.reindex c e ua ⟨um,t.mp idu _ c.hit⟩ bx y l m ?_⟩
  intro x z
  rw [← h _ z,map_at m (r _ z)]


end IU13B2.Dyadic.InternalTree.Loom
