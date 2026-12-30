import B2RivalRanks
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

local macro "row_tickets" : tactic => `(tactic| repeat first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq | apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.pair | apply relativeTicket.succ | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.neg | apply relativeTicket.imp)


def rowFloor (V : ZFCModel.{0}) (H β σ D δ X : V.obj) :=
  V.mem σ β ∧ V.mem δ σ ∧ (∀ x, V.mem x σ → ∃ y, V.mem y σ ∧ y = V.succ x) ∧
  V.atPair H σ D ∧ V.mem X D

def rowTest (V : ZFCModel.{0}) (B α X δ o e C EL ER ML MR Fl Fr Bdy ν W N : V.obj) :=
  ∃ β, V.mem β B ∧ ∃ v, V.mem v B ∧ ∃ w, V.mem w B ∧ ∃ η, V.mem η B ∧
  ∃ b, V.mem b B ∧ ∃ Y, V.mem Y B ∧ ∃ H, V.mem H B ∧ ∃ U, V.mem U B ∧
  ∃ σ, V.mem σ B ∧ ∃ D, V.mem D B ∧ ∃ E, V.mem E B ∧ ∃ S, V.mem S B ∧
    v = V.succ β ∧ w = V.succ v ∧ η = V.succ w ∧ b = V.succ η ∧ V.mem η α ∧
    rowLevels V B b Y H ∧ V.atPair H η U ∧ rowFloor V H β σ D δ X ∧
    rowNotebook V o e C EL ER ML MR Fl Fr Bdy U E S ∧
    rowDisplay V o e C U E S X δ ν β W N

theorem rowTest.ticket (V : ZFCModel.{0}) (α X δ o e C EL ER ML MR Fl Fr Bdy ν W N : Nat) :
    relativeTicket V (fun u s => rowTest V u (s α) (s X) (s δ) (s o) (s e) (s C) (s EL) (s ER)
      (s ML) (s MR) (s Fl) (s Fr) (s Bdy) (s ν) (s W) (s N)) := by
  unfold rowTest
  iterate 12 apply relativeTicket.some
  iterate 4
    apply relativeTicket.both
    · apply relativeTicket.succ
  apply relativeTicket.both
  · apply relativeTicket.mem
  apply relativeTicket.both
  · exact rowLevels.ticket V 7 6 5
  apply relativeTicket.both
  · apply relativeTicket.atPair
  apply relativeTicket.both
  · unfold rowFloor
    row_tickets
  apply relativeTicket.both
  · exact rowNotebook.ticket V (o+12) (e+12) (C+12) (EL+12) (ER+12)
      (ML+12) (MR+12) (Fl+12) (Fr+12) (Bdy+12) 4 1 0
  exact rowDisplay.ticket V (o+12) (e+12) (C+12) 4 1 0
    (X+12) (δ+12) (ν+12) 11 (W+12) (N+12)

abbrev lowerIn (G : SharpEMDecoder V) (B α X δ ν W N : V.obj) :=
  rowTest V B α X δ V.omega V.empty G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy ν W N


end IU13B2.Dyadic.InternalTree.Loom
