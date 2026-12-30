import B2OwnHeightAddress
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


theorem wordStretch.below (r : wordStretch V κ J W U N Z F A T π)
    (l : wordLetters V κ J U Z F L) (t : returnsBelow V J A) (p : omegaOneGood V κ)
    (h : Inaccessible V κ) (v : levels V κ H) (s : IU13B1.Large.Small V κ A)
    (d : V.mem i κ) : V.mem (V.app π (V.app L i)) κ := by
  obtain ⟨β,u,e,m,j⟩ := s
  obtain ⟨k,g,b,a⟩ := p.upper h u d
  obtain ⟨k',g',b',a'⟩ := p.upper h g h.2.1
  obtain ⟨α,r₀,z,c⟩ := p.above h g'
  have o := ord_mem r.ord r₀
  have w := o.1 _ z _ a'
  have y := o.1 _ z _ b'
  obtain ⟨R,q⟩ := heightKey.relation V U N Z F π e i (V.app π (V.app L i)) (V.app H α)
  have img : V.AtMost (V.app π (V.app L i)) (V.app H α) := by
    apply disjoint_codes q (fun _ hit => r.lower_key l d v r₀ w c (o.1 _ y _ a) (o.1 _ y _ b) m hit)
    intro x y k x' _ _ g g'
    obtain ⟨u,P,hu,rfl,s₁,rfl⟩ := heightKey.unpack r m g
    obtain ⟨w,Q,hw,rfl,s₂,e'⟩ := heightKey.unpack r m g'
    obtain ⟨q₁,q₂⟩ := ordered_inj e'
    obtain ⟨q₃,rfl⟩ := ordered_inj q₂
    exact r.returned t l d hu hw q₃ (j _ _ (r.entry _ hu).1 (r.entry _ hw).1 q₁) s₁ s₂ x'
  obtain ⟨γ,q,g⟩ := rank_level_small h v r₀
  exact (ord_compare (l.ordinal r d) r.ord).resolve_left
    (fun j => smaller h.1 q (V.trans (sub_bound j) (V.trans img g)))

end IU13B2.Dyadic.InternalTree.Loom
