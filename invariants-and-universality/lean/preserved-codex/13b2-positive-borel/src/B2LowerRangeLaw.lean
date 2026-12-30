import B2LowerRangeCut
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


def clipLaw (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ k, V.mem k X → V.Ordinal k → widthGuard V X w k →
    ∀ H, V.mem H X → stageLevel V X k H → ∀ K, V.mem K H →
      ∀ f, V.mem f X → ∀ D, V.mem D X → V.Map f K D → ∃ g, V.mem g H ∧ clipGraph V K H f g

theorem clipLaw.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X s => clipLaw V X (s 0)) := by
  unfold clipLaw
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply widthGuard.ticket | apply stageLevel.ticket | apply clipGraph.ticket |
    apply relativeTicket.map | apply relativeTicket.each | apply relativeTicket.inside |
    apply relativeTicket.imp | apply relativeTicket.hit

theorem clipLaw.bounded (V : ZFCModel.{0}) (x w : Nat) :
    relativeTicket V (fun _ s => clipLaw V (s x) (s w)) := by
  unfold clipLaw
  apply relativeTicket.inside
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply widthGuard.bounded | apply stageLevel.bounded | apply clipGraph.ticket |
    apply relativeTicket.map | apply relativeTicket.inside | apply relativeTicket.imp | apply relativeTicket.hit

theorem clipLaw.regular (h : Inaccessible V η) (v : levels V η H)
    (l : rowLimit V θ L) (s₁ : V.sub (V.app L θ) (V.app H η)) :
    clipLaw V (V.app L θ) V.omega := by
  intro k a o w D _ d K m f _ X _ t
  have r := widthGuard.up h v o (s₁ _ a) (widthGuard.enlarge l a w _)
  have b := ordinal_in_actual_rank l.ord l.levelsOk (at_top _ _) o a
  obtain ⟨W,p⟩ := l.levelsOk.restrict l.ord b
  rw [l.identify b d,l.levelsOk.agree p l.ord (below_top b) (at_top _ _)] at m ⊢
  exact clipGraph.make r p m t

end IU13B2.Dyadic.InternalTree.Loom
