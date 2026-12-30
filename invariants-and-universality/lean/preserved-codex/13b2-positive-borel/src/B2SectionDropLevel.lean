import B2SectionDropSeeds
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (sr : sameLower s₁ X B b Y N e C μ ℓ η A' T' p i' g₁)
include sr in
theorem sameLower.below (m : V.mem μ η) :
    V.mem (V.app e ℓ) (V.app b η) := by
  have d := sr.data
  have u := d.selected.source.trans
  have mc := d.level.ordinalSub d.ordinal u d.bounded _ m
  have ac := u _ d.cut _ mc
  have l := sr.after _ (d.lower.width mc)
  have a := sr.span.forward
  have key := (a.member ac d.bounded).mpr m
  rw [sr.before _ mc] at key
  have q := (d.lower.bridge.arrow.1.2 _ mc).1
  have o := d.lower.bridge.arrow.map_ordinal d.lower.bridge.target mc
    (ord_mem d.lower.ordinal d.lower.smaller)
  have p : V.mem ℓ (V.app i' η) := by
    rcases V.ord_compare d.lower.ordinal o with z|z
    · rwa [V.laws.ext _ _ (fun x => Iff.intro (d.lower.jump x) (z x))]
    have tr : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
      relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    have g : V.Ordinal (V.app i' η) :=
      (a.read tr (V.env η) (fun _ => d.bounded)).mp d.ordinal
    exact g.1 _ key _ z
  have t := (sr.span.returnMap.member l.1 (a.map.2 _ d.bounded).1).mpr p
  rwa [l.2,sr.span.arrows _ d.bounded] at t

include sr in
theorem sameLower.oldLevel (m : V.mem μ η) (l : V.mem Z₀ Y)
    (y : V.isTrans Y) (w : V.mem (V.app e Z₀) B)
    (v : stageLevel V B (V.app e ℓ) (V.app e Z₀)) : V.mem Z₀ s₁.B := by
  have d := sr.data
  have a := d.selected
  have t := a.high.close.2.2.2.1
  have u := a.arrow.map_ordinal a.high.trans d.bounded d.ordinal
  have h := (stageLevel.image a.arrow a.source.trans a.high.trans d.bounded d.cut).mp d.level
  have z := t.compare (a.arrow.1.2 _ d.bounded).1 u (a.arrow.1.2 _ d.cut).1 h (sr.below m) w v
  rw [d.image] at z
  exact (innerEmbedding.ofFull a.image y a.target).member l d.target |>.mp z

end IU13B2.Dyadic.InternalTree.Loom
