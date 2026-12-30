import B2OrdinarySection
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


structure axisHeights (V : ZFCModel.{0}) (δ ξ χ H κ Y η : V.obj) : Prop where
  woodin : Woodin V δ
  lower : V.mem δ ξ
  target : V.mem ξ η
  room : regularRoom V κ Y η
  high : V.mem κ χ
  size : uncountableHeight V χ
  levelsOk : levels V χ H
  bounded : boundedOmega V χ
  closed : scaleClosure V χ

theorem axisPacket.place (p : axisPacket (levyPresentation V δ) R π κ γ ξ T U P Q)
    (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ χ H K Y η, axisHeights V δ ξ χ H K Y η := by
  have t := p.heightAbove a w.1.1.1
  obtain ⟨K,Y,η,h,i⟩ := regularRoom.above p.outer.height (p.outer.height.1 _ t _ w.1.2.1)
  obtain ⟨χ,c,b,u,l⟩ := scaleClosure.above h.rank.ord h.rank.infinite
  obtain ⟨H,g⟩ := levels.exists_of_ordinal c.1.1
  exact ⟨_,_,_,_,_,w,t,i,h,b,c,g,u,l⟩

theorem axisHeights.scene (a : axisHeights V δ ξ χ H κ Y η)
    (v : fixedFrame V L I J U F) (x : V.app L V.empty = V.app H χ)
    (r : risingStock V W) (c : Count V G₁) (e : issuedEdges V L I J W G₁) :
    scaleDiagram V L I J U F (V.app Y κ) := by
  have z := a.size.1.1
  have q := z.1 _ a.high _ a.room.lower
  have t := z.1 _ q _ a.target
  refine ⟨v,?_,_,_,_,_,_,a.size,a.levelsOk,x,a.bounded,a.closed,a.woodin.1,z.1 _ t _ a.lower,r,c,e⟩
  rw [x,← a.levelsOk.agree a.room.rank.levelsOk z (below_top a.high) (at_top _ _)]
  exact a.levelsOk.mono z (at_top _ _) a.high

end IU13B2.Dyadic.InternalTree.Loom
