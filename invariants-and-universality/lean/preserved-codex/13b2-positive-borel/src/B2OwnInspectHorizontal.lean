import B2OwnInspectMix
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


theorem inspection.horizontal (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (d : V.mem i κ) (e : V.mem j κ) (ij : V.mem i j)
    (l : relativeLast V (sharpMarkedDefBase V B) (shiftPoint V π L j) W)
    (q : V.mem c (s 0)) (m₀ : V.mem m V.omega) (n₀ : V.mem n V.omega)
    (a₀ : V.mem a Y) (b₀ : V.mem b Y) (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (pa : paddedMap V m a) (pb : paddedMap V m b)
    (g : indexWord V κ i j n z) (g' : indexWord V κ i j n t₀)
    (h : indexMix V π L i n z t₀ a b) :
    roomAnswer V Y s (shiftPoint V π L j) c a ↔ roomAnswer V Y s (shiftPoint V π L j) c b := by
  obtain ⟨_,f,x⟩ := risingTuple.support n₀ g.tuple
  obtain ⟨_,f',x'⟩ := risingTuple.support n₀ g'.tuple
  obtain ⟨_,t,b,b',_⟩ := f.merge f'
  obtain ⟨D,R,u,v,p,i₀,j₀,k,y,y'⟩ := r.position d e a₀ b₀ t
  obtain ⟨P,eq,le,w⟩ := p.word d i₀ j₀ g (fun _ a => k _ (b _ (x _ a)))
  obtain ⟨Q,eq',le',w'⟩ := p.word d i₀ j₀ g' (fun _ a => k _ (b' _ (x' _ a)))
  have a₁ := p.index e j₀
  have u₁ := (r.point e).1
  obtain ⟨_,l',_,ne,o⟩ := p.lower j₀
  have ne' := (r.site e l).2.1
  have m₁ := (p.env y a₀ a₁ u₁ o (r.ordinal e) l' l ne ne').mp am
  have m₂ := (p.env y' b₀ a₁ u₁ o (r.ordinal e) l' l ne ne').mp bm
  have mix := p.mix d i₀ g.1.1 g'.1.1 w w' y y' a₀ b₀ am bm m₁ m₂ h
  have test := r.agreement.horizontal (p.place.map.2 _ i₀).1 (p.place.map.2 _ j₀).1
    (p.place.order _ _ i₀ j₀ ij) q m₀ n₀ eq eq' le le' m₁ m₂
    ((p.inside y).mp a₀) ((p.inside y').mp b₀)
    (p.padded y a₀ am m₁ pa) (p.padded y' b₀ bm m₂ pb)
    (fun _ m => mix _ (V.omega_ord.1 _ m₀ _ m))
  exact (p.answer y a₁ a₀ u₁ q).trans (test.trans (p.answer y' a₁ b₀ u₁ q).symm)

end IU13B2.Dyadic.InternalTree.Loom
