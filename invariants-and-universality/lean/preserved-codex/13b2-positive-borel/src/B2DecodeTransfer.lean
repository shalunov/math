import B2DecodeRestore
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



def regionDecoder (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ θ, V.mem θ X → V.Ordinal θ → V.mem w θ → stageRegular V X θ →
    ∀ D, V.mem D X → stageLevel V X θ D → stageDecoder V D

theorem stageDecoder.bounded (V : ZFCModel.{0}) (i : Nat) :
    relativeTicket V (fun _ s => stageDecoder V (s i)) := by
  unfold stageDecoder
  apply relativeTicket.inside
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  apply relativeTicket.inside
  iterate 3 apply relativeTicket.hit
  exact stageDecoding.ticket V 4 3 2 1 0

theorem regionDecoder.ticket (V : ZFCModel.{0}) (i : Nat) :
    relativeTicket V (fun X s => regionDecoder V X (s i)) := by
  unfold regionDecoder
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply stageDecoder.bounded | apply stageLevel.ticket |
    apply stageRegular.ticket | apply relativeTicket.imp |
    apply relativeTicket.each | apply relativeTicket.mem

theorem regionDecoder.high (h : Inaccessible V κ) (v : levels V κ H) (w' : V.mem V.omega w) :
    regionDecoder V (V.app H κ) w := by
  intro θ m o e r D _ d
  have t := stageLevel.root h v o m
  obtain ⟨L,s'⟩ := v.restrict h.1.1 t
  rw [stageLevel.identify h v t d,v.agree s' h.1.1 (below_top t) (at_top _ _)]
  exact stageDecoder.regular s' (stageRegular.rank h v m o r) (o.1 _ e _ w')

theorem regionDecoder.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem w X) : regionDecoder V X w ↔ regionDecoder V Y (V.app j w) :=
  (innerEmbedding.ofFull e a b).read (regionDecoder.ticket V 0) (V.env w) (fun _ => m)

theorem stageDecoder.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem w X) : stageDecoder V X ↔ stageDecoder V Y :=
  (innerEmbedding.ofFull e a b).read (stageDecoder.ticket V) (V.env w) (fun _ => m)

end IU13B2.Dyadic.InternalTree.Loom
