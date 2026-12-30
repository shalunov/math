import B2FoldTruthRank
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


def foldCount (V : ZFCModel.{0}) (w X A : V.obj) :=
  V.mem A X ∧ ∃ g, V.mem g X ∧ V.Map g A w ∧ foldInj V g

theorem foldCount.ticket (V : ZFCModel.{0}) (w X A : Nat) :
    relativeTicket V (fun _ s => foldCount V (s w) (s X) (s A)) := by
  unfold foldCount
  repeat' first | apply relativeTicket.map | apply foldInj.ticket | apply relativeTicket.hit |
    apply relativeTicket.both | apply relativeTicket.mem

theorem foldCount.iff : foldCount V V.omega X A ↔ stageCount V X A := by
  constructor
  · rintro ⟨z,g,u,t,h⟩
    exact ⟨z,g,u,t,(foldInj.iff t).mp h⟩
  rintro ⟨z,g,u,t,h⟩
  exact ⟨z,g,u,t,(foldInj.iff t).mpr h⟩

def foldInput (V : ZFCModel.{0}) (X w D Z j Q k : V.obj) :=
  widthGuard V X w k ∧ V.isTrans D ∧ V.isTrans Z ∧ V.Map j D Z ∧
  foldCount V w Z j ∧ foldCount V w Z D ∧ V.isTrans Q ∧ V.sub Q Z ∧ V.sub k Q ∧
  V.mem k Z ∧ ∃ g, V.mem g X ∧ V.Map g Q k ∧ foldInj V g

theorem foldInput.ticket (V : ZFCModel.{0}) (w D Z j Q k : Nat) :
    relativeTicket V (fun X s => foldInput V X (s w) (s D) (s Z) (s j) (s Q) (s k)) := by
  unfold foldInput Sets.isTrans
  repeat' first | apply widthGuard.ticket | apply foldCount.ticket | apply foldInj.ticket |
    apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both |
    apply relativeTicket.inside | apply relativeTicket.mem | apply relativeTicket.some

def foldSquare (V : ZFCModel.{0}) (D i j π : V.obj) :=
  ∀ x, V.mem x D → ∃ y, V.atPair i x y ∧ ∃ z, V.atPair j x z ∧ V.atPair π y z

theorem foldSquare.ticket (V : ZFCModel.{0}) (D i j π : Nat) :
    relativeTicket V (fun _ s => foldSquare V (s D) (s i) (s j) (s π)) := by
  unfold foldSquare
  repeat' first | apply relativeTicket.inside | apply relativeTicket.output | apply relativeTicket.atPair

end IU13B2.Dyadic.InternalTree.Loom
