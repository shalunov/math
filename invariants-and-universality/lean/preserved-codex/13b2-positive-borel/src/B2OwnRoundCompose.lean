import B2OwnRoundReturn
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



theorem storedCut.withRoot (p : storedCut V D X j δ W κ ρ)
    (u : upperPath V D B k δ W) (e : Elementary V X B f)
    (eq : ∀ x, V.mem x D → V.app k x = V.app f (V.app j x))
    (low : V.mem ρ μ) (o : V.Ordinal μ) (fix : ∀ x, V.mem x μ → V.app f x = x) :
    storedCut V D B k δ W κ ρ := by
  obtain ⟨v,g,_⟩ := p.path.retain p.small p.large p.level p.exactLevel e u.target
    (fun _ b => fix _ (o.1 _ low _ b)) (fix _ low)
  refine ⟨u,p.large,p.small,p.below,v,g,?_⟩
  intro x h
  have xr := p.large.1.1.1 _ p.below _ h
  have xd := u.source _ u.height _ (u.root.large.1.1.1 _ p.small _ xr)
  rw [eq _ xd,p.fixed _ h,fix _ (o.1 _ low _ xr)]

theorem letterSpace.raise (s : letterSpace V T μ N m ℓ)
    (o : V.Ordinal w) (b : V.mem ℓ w) : letterSpace V T μ N m w := by
  obtain ⟨η,A,y,e⟩ := s
  exact ⟨η,A,o.1 _ b _ y,e⟩

theorem sharedRank.further (h : sharedRank V X T ℓ)
    (p : upperPath V D T i δ W) (u : upperPath V D B k δ W)
    (s : sharedRank V T B w) (hw : Inaccessible V w) (wd : V.mem w δ)
    (lw : V.mem ℓ w) : sharedRank V X B ℓ := by
  obtain ⟨A,e,g,v,t⟩ := h
  have wt := p.target _ (show V.mem δ T from p.fixed ▸ (p.arrow.1.2 _ p.height).1) _ wd
  have wb := u.target _ (show V.mem δ B from u.fixed ▸ (u.arrow.1.2 _ u.height).1) _ wd
  obtain ⟨ab,q⟩ := s.matchLevel u.tower.1 p.tower.2 u.tower.2 hw.1.1 wt wb
    (widthGuard.down hw T) (widthGuard.down hw B) p.target u.target lw g t
  exact ⟨A,e,ab,v,q⟩

end IU13B2.Dyadic.InternalTree.Loom
