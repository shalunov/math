import B2WidthMove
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


def widthOffer (V : ZFCModel.{0}) (X w Q k ℓ P : V.obj) :=
  ∃ B f, V.atPair P B f ∧
  ∃ T, V.mem T X ∧ widthClosed V X w T ∧ ∃ i, V.mem i X ∧ earlierContract V Q k ℓ B f T i ∧
  ∃ I, V.mem I X ∧ ∃ K, V.mem K X ∧ ∃ Z, V.mem Z X ∧ ∃ R, V.mem R X ∧
  ∃ E, V.mem E X ∧ ∃ F, V.mem F X ∧ ∃ W, V.mem W X ∧ ∃ q, V.mem q X ∧
    earlierStock V w Q k ℓ I K Z R E F ∧
    subtreeQuotient V Q T i I K E F W q ∧ subtreeRead V Q T i I ∧
    returnSlice V X Q k ℓ T i I K E F W q ∧ seedReading V i I E ∧ seedReading V i R F ∧
    ∃ D, V.atPair i K D ∧ V.sub I D

theorem widthOffer.ticket (V : ZFCModel.{0}) (w a k l p : Nat) :
    relativeTicket V (fun X s => widthOffer V X (s w) (s a) (s k) (s l) (s p)) := by
  unfold widthOffer
  apply relativeTicket.anyEdge
  apply relativeTicket.some
  apply relativeTicket.both
  · apply widthClosed.ticket
  apply relativeTicket.some
  apply relativeTicket.both
  · apply earlierContract.ticket
  iterate 8 apply relativeTicket.some
  apply relativeTicket.both
  · apply earlierStock.ticket
  apply relativeTicket.both
  · apply subtreeQuotient.formula
  apply relativeTicket.both
  · apply subtreeRead.formula
  apply relativeTicket.both
  · apply returnSlice.ticket
  repeat' first | apply relativeTicket.both | apply seedReading.ticket |
    apply relativeTicket.output | apply relativeTicket.sub

theorem earlierDirectory.widthAt (u : earlierDirectory V δ W F ℓ θ A D)
    (z : earlierGraphs V A X P) (w : V.isTrans X) (x : V.mem D X) (s : V.sub X U)
    (h : Inaccessible V ν) (v : levels V ν H) (r : U = V.app H ν)
    (aq : V.mem Q A) (q : V.mem Q U) (a : Inaccessible V η)
    (l : levels V η L) (y : Q = V.app L η) (p : V.mem ℓ η)
    (m : V.mem k F) (chk : widthGuard V U V.omega ℓ) : widthOffer V U V.omega Q k ℓ P := by
  subst Q U
  obtain ⟨R,Y,j,b,be⟩ := u k m
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y w
  have t := split (split (split (split (w _ x _ be)).2).2).2
  have df := (z b.T b.f).mpr ⟨t.1,(split t.2).1,b.after,b.step⟩
  have tq := l.trans a.1.1 (at_top _ _)
  obtain ⟨c,g⟩ := b.slice aq tq ⟨ℓ,l.ordinals a.1.1 (at_top _ _) _ p⟩
  have big := v.trans h.1.1 (at_top _ _)
  have y₀ : V.mem c.T (V.app H ν) := g.target.symm ▸ big _ (s _ t.1) _ (b.step.1.2 _ aq).1
  have low := c.subtreeLow a l rfl p
  have cl := low.realize l a rfl
  have vals := big _ q
  have sm := cl.small v h q low.labels y₀
  have small := seedClosed.rank a l (a.1.1.1 _ p _ c.issuer.kell)
  have read := low.readings a l rfl
  have lg := widthGuard.up h v (ord_mem a.1.1 p) (vals _ (l.ordinals a.1.1 (at_top _ _) _ p)) chk
  have kk := a.1.1.1 _ p _ c.issuer.kell
  have cl₀ := c.countablyClosed l a rfl kk (c.inaccessibleExact l a rfl kk lg)
  exact ⟨_,_,df,_,y₀,fun _ _ z => cl₀ _ z,_,rank_map_mem h v q y₀ c.step.1,g.contract low,
    _,vals _ low.labels,_,vals _ low.tuples,_,vals _ low.src,_,vals _ low.dst,
    _,vals _ low.unary,_,vals _ low.binary,_,sm.1,_,sm.2,low.stock a l rfl,cl,
    (subtreeRead.iff c.step.1).mpr (c.issue.literalSpan c.before c.after c.step.1 small).2.2.1,
    c.returnSliceRealized h v rfl q y₀ low.labels,read.1,read.2,_,
    (c.step.1.2 _ low.tuples).2,c.labelImage low.crit (chartBase.rank a l) low.tuples⟩

end IU13B2.Dyadic.InternalTree.Loom
