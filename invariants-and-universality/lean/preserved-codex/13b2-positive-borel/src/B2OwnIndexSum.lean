import B2OwnIndexPairs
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


def shiftRow (V : ZFCModel.{0}) (i a f y : V.obj) : Prop :=
  V.sub i y ∧ (∀ u, V.mem u a → ∃ z, V.mem z y ∧ V.atPair f u z) ∧
    ∀ z, V.mem z y → V.mem z i ∨ ∃ u, V.mem u a ∧ V.atPair f u z

def shiftGraph (V : ZFCModel.{0}) (i a y f : V.obj) : Prop :=
  V.Map f a y ∧ shiftRow V i a f y ∧
    ∀ u, V.mem u a → ∀ z, V.mem z y → V.atPair f u z → shiftRow V i u f z

theorem shiftGraph.form (V : ZFCModel.{0}) (i a y f : Nat) :
    V.D (fun s => shiftGraph V (s i) (s a) (s y) (s f)) := by
  unfold shiftGraph shiftRow
  sets16410

theorem shiftGraph.ticket (V : ZFCModel.{0}) (i a y f : Nat) :
    relativeTicket V (fun _ s => shiftGraph V (s i) (s a) (s y) (s f)) := by
  unfold shiftGraph shiftRow
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both |
    apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.either |
    apply relativeTicket.atPair | apply relativeTicket.mem | apply relativeTicket.imp

theorem shiftGraph.lower (h : shiftGraph V i a y f) (u : V.mem x a) :
    shiftRow V i x f (V.app f x) :=
  h.2.2 _ u _ (h.1.2 _ u).1 (h.1.2 _ u).2

theorem shiftRow.copy (h : shiftRow V i a f y) (g : shiftRow V i a F Y)
    (m : V.Map f b B) (n : V.Map F c D) (s : ∀ z, V.mem z a → V.app f z = V.app F z) :
    y = Y := by
  apply V.laws.ext
  intro z
  constructor
  · intro k
    rcases h.2.2 _ k with t|⟨x,l,r⟩
    · exact g.1 _ t
    obtain ⟨_,u,v⟩ := g.2.1 _ l
    rwa [← map_at n v,← s _ l,map_at m r] at u
  intro k
  rcases g.2.2 _ k with t|⟨x,l,r⟩
  · exact h.1 _ t
  obtain ⟨_,u,v⟩ := h.2.1 _ l
  rwa [← map_at m v,s _ l,map_at n r] at u

end IU13B2.Dyadic.InternalTree.Loom
