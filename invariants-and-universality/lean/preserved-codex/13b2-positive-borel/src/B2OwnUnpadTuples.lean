import B2OwnUnpadPreimage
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


theorem inspection.ticket_tuples (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) (f : pointRange V κ π L I)
    (d : V.mem i I) (e : V.mem j I) (ij : V.mem i j)
    (l : relativeLast V (sharpMarkedDefBase V B) j W) {C S : V.obj}
    (u : sharpEMTicketFrame V B W C E S) (q : V.mem c C)
    (w : V.mem n V.omega)
    (g : sharpEMFrameLater V W (fun x => V.mem x I ∧ V.mem x j) i n z)
    (g' : sharpEMFrameLater V W (fun x => V.mem x I ∧ V.mem x j) i n t₀)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W) (h : tupleAssignment V i n z t₀ a b) :
    V.atPair S c a ↔ V.atPair S c b := by
  obtain ⟨i₀,p,rfl⟩ := f.hit i d
  obtain ⟨j₀,t,rfl⟩ := f.hit j e
  obtain ⟨x,hx,kx⟩ := r.preimage f p t g
  obtain ⟨y,hy,ky⟩ := r.preimage f p t g'
  apply r.ticket_horizontal p t ((r.increasing p t).mp ij) l u q w hx hy am bm
  intro k kw
  apply (h _ kw).imp_right
  rintro ⟨v,o,ma,mb⟩
  exact ⟨_,o,ma.trans (kx _ o),mb.trans (ky _ o)⟩

end IU13B2.Dyadic.InternalTree.Loom
