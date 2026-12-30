import B2DistantRetain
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


structure storedCut (V : ZFCModel.{0}) (D T i δ W κ η : V.obj) : Prop where
  path : upperPath V D T i δ W
  large : Inaccessible V η
  small : V.mem η δ
  below : V.mem κ η
  level : V.mem (V.app W η) T
  exactLevel : stageLevel V T η (V.app W η)
  fixed : ∀ x, V.mem x κ → V.app i x = x

theorem storedCut.advance (p : storedCut V D T i δ W κ η)
    (e : Elementary V T B j) (b : V.isTrans B) (c : omegaRosterClosed V B)
    (fixed : ∀ t, V.mem t η → V.app j t = t)
    (he : V.app j η = η) (hd : V.app j δ = δ) :
    ∃ k, (∀ x, V.mem x D → V.app k x = V.app j (V.app i x)) ∧
      storedCut V D B k δ W κ η ∧ (∀ x, V.mem x (V.app W η) → V.app j x = x) := by
  have a := p.path
  obtain ⟨u,v,_⟩ := a.retain p.small p.large p.level p.exactLevel e b fixed he
  obtain ⟨k,f,m⟩ := actual_elementary_composition a.arrow e
  have keep := (m _ a.height).trans (by rw [a.fixed,hd])
  refine ⟨k,m,⟨⟨a.root,a.source,b,f,a.height,keep,a.levelsIn,a.segments,c⟩,
    p.large,p.small,p.below,u,v,?_⟩, a.fixedLower p.small p.large p.level e b fixed⟩
  intro x l
  have r := p.large.1.1.1 _ p.below _ l
  have d := a.source _ a.height _ (a.root.large.1.1.1 _ p.small _ r)
  rw [m _ d,p.fixed _ l,fixed _ r]

theorem storedCut.childLevel (p : storedCut V D T i δ W κ η)
    (b : V.mem μ η) :
    V.mem (V.app W μ) T ∧ stageLevel V T μ (V.app W μ) := by
  have v := p.path.root.base
  have o := p.path.root.large.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o p.small
  have st := p.path.target _ p.level
  rw [v.agree v₁ o (below_top p.small) (at_top _ _)] at st
  rw [v.agree v₁ o (below_top p.small) (below_top b)]
  exact ⟨st _ (column_level v₁ b),stageLevel.inLarger p.large v₁ b st⟩

end IU13B2.Dyadic.InternalTree.Loom
