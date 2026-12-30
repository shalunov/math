import B2FiberJointDomain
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.trim (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (r₀ : fiberChange V f a b K K r) (e : ∀ y, V.mem y D → V.mem (V.app r y) C) :
    ∃ u, fiberChange V f a b D C u := by
  obtain ⟨u,t,z⟩ := chartRestrict r₀.1 i.sub (fun _ y => y)
  have s' : V.Map u D C := ⟨t.1,fun _ w => ⟨by rw [z _ w]; exact e _ w,(t.2 _ w).2⟩⟩
  have b' : V.sub u r := by
    intro w m
    obtain ⟨x,k,rfl⟩ := t.1 _ m
    rw [z _ k]
    exact (r₀.1.2 _ (i.sub _ k)).2
  have h := c₀.base
  have k := c₀.allRows i.label
  have v := c₀.lowMap k k r₀.1
  have l := c₀.lowMap i j₀ s'
  have inc := (h.arrow.sub_iff h.source h.target l v).mpr b'
  have j := elementary_literal_map_image h.arrow h.source h.target
    (c₀.lowSubset i.sub) (c₀.lowSubset j₀.sub) l s'
  have m := elementary_literal_map_image h.arrow h.source h.target h.small h.small v r₀.1
  have g := (j.2 _ i.hit).2
  have eq := (map_at m (show V.atPair (V.app f r) a _ from inc _ g)).symm.trans (map_at m r₀.2)
  exact ⟨u,s',by rwa [← eq]⟩

include c₀ in
theorem fiberModel.joint (i : fiberIndex V I K f a D) (k : fiberIndex V I K f b C) :
    ∃ t L u v, fiberIndex V I K f t L ∧ fiberChange V f t a L D u ∧
      fiberChange V f t b L C v := by
  obtain ⟨t,r,s',z,w,q,b₁,b₂⟩ := c₀.projections i.label k.label
  obtain ⟨r',u⟩ := c₀.project z i.label w b₁
  obtain ⟨s₀,v⟩ := c₀.project z k.label q b₂
  obtain ⟨L,m,h₁,h₂⟩ := c₀.preimages z i k u v
  obtain ⟨l,g⟩ := c₀.trim m i u h₁
  obtain ⟨l',g'⟩ := c₀.trim m k v h₂
  exact ⟨_,_,_,_,m,g,g'⟩


end IU13B2.Dyadic.InternalTree.Loom
