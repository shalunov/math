import B2StrictCopySuccessor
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


def clipGraph (V : ZFCModel.{0}) (K H f g : V.obj) :=
  V.Map g K H ∧ ∀ t, V.mem t K → ∀ y, V.mem y H → V.atPair f t y → V.atPair g t y

theorem clipGraph.make (h : Inaccessible V η) (v : levels V η L)
    (m : V.mem K (V.app L η)) (a : V.Map f K D) :
    ∃ g, V.mem g (V.app L η) ∧ clipGraph V K (V.app L η) f g := by
  let H := V.app L η
  obtain ⟨R,r⟩ := V.relate K H (push H (V.env f))
    (fun s => ∀ y, V.mem y (s 2) → V.atPair (s 3) (s 0) y → y = s 1) (by sets16410)
  change V.Rel K H R (fun t z => ∀ y, V.mem y H → V.atPair f t y → y = z) at r
  obtain ⟨g,q,u⟩ := select r (by
    intro t _
    by_cases b : V.mem (V.app f t) H
    · exact ⟨_,b,fun _ _ z => (map_at a z).symm⟩
    exact ⟨K,m,fun _ s z => (b (by rwa [map_at a z])).elim⟩)
  obtain ⟨B,b,y⟩ := rank_image_closed h v m q
  have n : V.Map g K B :=
    ⟨q.1,fun _ p => ⟨(y _).mpr ⟨_,p,(q.2 _ p).2⟩,(q.2 _ p).2⟩⟩
  refine ⟨g,rank_map_mem h v m b n,q,?_⟩
  intro t z x l w
  rw [u _ z _ l w]
  exact (q.2 _ z).2

theorem clipGraph.ticket (V : ZFCModel.{0}) (k h f g : Nat) :
    relativeTicket V (fun _ s => clipGraph V (s k) (s h) (s f) (s g)) := by
  unfold clipGraph
  repeat' first | apply relativeTicket.map | apply relativeTicket.atPair | apply relativeTicket.inside |
    apply relativeTicket.both | apply relativeTicket.imp

end IU13B2.Dyadic.InternalTree.Loom
