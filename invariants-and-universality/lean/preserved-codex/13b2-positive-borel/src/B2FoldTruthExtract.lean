import B2FoldTruthLaw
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


theorem foldOutput.chart {g : V.obj} (s₁ : foldOutput V X V.omega D Z j Q k Y i π g)
    (c : chartLists V X) (a : V.mem Y X) (b : V.mem Z X) (r : stageChart V D Z j) :
    foldedChart V D Z j Q k Y i π ∧ V.mem k Y ∧ V.app π k = k ∧ V.Map g k Y ∧ V.Onto g k Y := by
  obtain ⟨t,m,u,w,h,l,f,z,q,d,n,o⟩ := s₁
  have e := h.sound c a b
  have sq (x) (v : V.mem x D) : V.app π (V.app i x) = V.app j x := by
    obtain ⟨y,y₁,z,z₁,p⟩ := d _ v
    rw [map_at m y₁,map_at r.arrow.1 z₁,map_at e.1 p]
  have fixed (x) (v : V.mem x Q) := map_at e.1 (f _ v)
  obtain ⟨S,p⟩ := V.relate Y k (V.env g) (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel Y k S (fun x y => V.atPair g y x) at p
  obtain ⟨v,v₁,v₂⟩ := select p o
  have sm : V.AtMost Y k := by
    refine ⟨_,v₁,?_⟩
    intro x y hx hy eq
    exact (map_at n (v₂ _ hx)).symm.trans ((congrArg (V.app g) eq).trans (map_at n (v₂ _ hy)))
  refine ⟨⟨⟨r.source,t,wideCancel r.arrow e m sq,foldCount.iff.mp u,foldCount.iff.mp w⟩,
    sm,e,l,fixed,sq,?_⟩,z,map_at e.1 q,n,?_⟩
  · intro x y b
    exact e.2.1 _ _ (m.2 _ y).1 (l _ b) ((sq _ y).trans (fixed _ b).symm)
  intro y b
  obtain ⟨x,z,w⟩ := o _ b
  exact ⟨_,z,map_at n w⟩

structure internalFold (V : ZFCModel.{0}) (X D Z j Q k N Y i π : V.obj) : Prop where
  chart : foldedChart V D Z j Q k Y i π
  target : V.mem Y X
  graph : V.mem i X
  inverse : V.mem π X
  width : V.mem k Y
  fixed : V.app π k = k
  drop : V.mem Y N
  roster : ∃ g, V.mem g X ∧ V.mem g N ∧ V.Map g k Y ∧ V.Onto g k Y

end IU13B2.Dyadic.InternalTree.Loom
