import B2OwnInspectPoints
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


theorem inspection.vertical (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (d : V.mem i κ) (e : V.mem j κ) (ij : V.mem i j)
    (l : relativeLast V (sharpMarkedDefBase V B) (shiftPoint V π L i) W)
    (q : V.mem c (s 0)) (m₀ : V.mem m V.omega)
    (a₀ : V.mem a Y) (a₁ : V.Map a V.omega W) (b : paddedMap V m a) :
    roomAnswer V Y s (shiftPoint V π L i) c a ↔ roomAnswer V Y s (shiftPoint V π L j) c a := by
  obtain ⟨_,f,_⟩ := r.towordSystem.support (r.letters.map.2 i d).1
  obtain ⟨D,R,_,_,p,u,v,_,z,_⟩ := r.position d e a₀ a₀ f
  have h := p.index d u
  have k := p.index e v
  have w := (r.point d).1
  obtain ⟨_,l',em,ne,o⟩ := p.lower u
  have g := (p.env z a₀ h w o (r.ordinal d) l' l ne (r.site d l).2.1).mp a₁
  have t := r.agreement.vertical (p.place.map.2 _ u).1 (p.place.map.2 _ v).1
    (p.place.order _ _ u v ij) l' em q m₀ g ((p.inside z).mp a₀) (p.padded z a₀ a₁ g b)
  exact (p.answer z h a₀ w q).trans (t.trans (p.answer z k a₀ (r.point e).1 q).symm)

end IU13B2.Dyadic.InternalTree.Loom
