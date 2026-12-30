import B2OwnRoundFront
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}

variable {X₂ W₂ T₂ E₂ f₂ j₂ k₃ f₃ μ₃ Y₃ w₃ : V.obj}

def oddWord (V : ZFCModel.{0}) (B X ξ K j m k u v g : V.obj) :=
  V.mem g B ∧ V.Map g k ξ ∧ V.mem (V.ordered k (V.ordered u (V.ordered v g))) X ∧
    V.atPair K (V.ordered g m) j

theorem reachedWord.result (h : reachedWord V B X ξ K f j m k u v) :
    ∃ g, V.sub f g ∧ oddWord V B X ξ K j m k u v g := by
  obtain ⟨g,gb,sub,map,_,_,_,_,_,_,_,_,rfl,rfl,rfl,hit,rfl,tag⟩ := h
  exact ⟨g,sub,gb,map,hit,tag⟩

theorem sharedRank.selfOf (p : upperPath V D T i δ W) (b : V.mem ℓ δ) :
    sharedRank V T T ℓ := by
  have dt : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  obtain ⟨A,e,v,_⟩ := p.tower.1 _ (p.target _ dt _ b) (ord_mem p.root.large.1.1 b)
  exact ⟨A,e,e,v,v⟩

theorem upperPath.laterOverlap (p : upperPath V D T i δ W)
    (u : upperPath V D B k δ W) (u' : upperPath V D X f δ W)
    (s : sharedRank V T B w) (s' : sharedRank V B X ℓ)
    (b : Inaccessible V w) (b' : Inaccessible V ℓ) (l : V.mem ℓ δ)
    (t : V.mem w ℓ) (h : sharedRank V Q T η) (y : V.mem η w) :
    sharedRank V Q X η :=
  (h.further p u s b (p.root.large.1.1.1 _ l _ t) y).further u u' s' b' l (b'.1.1.1 _ t _ y)

end IU13B2.Dyadic.InternalTree.Loom
