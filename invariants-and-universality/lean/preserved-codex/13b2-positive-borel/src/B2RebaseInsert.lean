import B2RebaseOwned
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



def regionInsert (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ θ, V.mem θ X → V.Ordinal θ → V.mem w θ → stageRegular V X θ →
    ∀ D, V.mem D X → stageLevel V X θ D → chartInsert V D

theorem chartInsert.bounded (V : ZFCModel.{0}) (i : Nat) :
    relativeTicket V (fun _ s => chartInsert V (s i)) := by
  unfold chartInsert
  repeat' first | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff |
    apply relativeTicket.either | apply relativeTicket.mem | apply relativeTicket.eq

theorem regionInsert.ticket (V : ZFCModel.{0}) (i : Nat) :
    relativeTicket V (fun X s => regionInsert V X (s i)) := by
  unfold regionInsert
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply chartInsert.bounded | apply stageLevel.ticket |
    apply stageRegular.ticket | apply relativeTicket.imp |
    apply relativeTicket.each | apply relativeTicket.mem

theorem regionInsert.high (h : Inaccessible V κ) (v : levels V κ H) (w' : V.mem V.omega w) :
    regionInsert V (V.app H κ) w := by
  intro θ m o e r D _ d
  have t := stageLevel.root h v o m
  obtain ⟨L,s'⟩ := v.restrict h.1.1 t
  rw [stageLevel.identify h v t d,v.agree s' h.1.1 (below_top t) (at_top _ _)]
  exact (chartBase.regular (o.1 _ e _ w') (stageRegular.rank h v m o r) s').insert

theorem regionInsert.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem w X) : regionInsert V X w ↔ regionInsert V Y (V.app j w) :=
  (innerEmbedding.ofFull e a b).read (regionInsert.ticket V 0) (V.env w) (fun _ => m)


theorem stagePreparation.adjoin (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (bw : V.mem V.omega β) (nw : V.mem n V.omega) :
    chartInsert V (V.app D n) := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  have u : regionInsert V (V.app L V.empty) β := by
    rw [x]
    exact regionInsert.high h v bw
  have a := (regionInsert.shift e (r.diagram.ranks _ z) (r.diagram.ranks _ nw) c.rootHeight.1).mp u
  have d := c.original.1.2.1 _ nw
  have b := c.original.2 _ nw
  have k := s₃.full.2 _ nw
  exact a _ d.1 d.2 (b.2 _ v') b.1 _ k.1 k.2.1


theorem initialCompression.insert {C : V.obj} (t : initialCompression V Q D i n C β j Y u e)
    (a : chartInsert V (V.app D n)) : chartInsert V Y :=
  (t.fold.embedding.transfer3 (chartInsert.form V)
    t.fold.chart.inside.1 t.fold.chart.inside.1 t.fold.chart.inside.1).mpr a

end IU13B2.Dyadic.InternalTree.Loom
