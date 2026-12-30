import B2SegmentCopyLevels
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


theorem stageTower.bounded (V : ZFCModel.{0}) (x : Nat) :
    relativeTicket V (fun _ s => stageTower V (s x)) := by
  unfold stageTower
  apply relativeTicket.inside
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  unfold Sets.isTrans
  repeat' first | apply stageLevel.bounded | apply relativeTicket.inside |
    apply relativeTicket.hit | apply relativeTicket.imp | apply relativeTicket.eq |
    apply relativeTicket.mem | apply relativeTicket.both

def segmentTower (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ α, V.mem α X → V.Ordinal α → V.mem w α → stageRegular V X α →
    ∀ D, V.mem D X → stageLevel V X α D → stageTower V D ∧
      ∀ k, V.mem k D → V.Ordinal k → V.mem k α ∧
        ∀ C, V.mem C X → stageLevel V X k C → V.mem C D ∧ stageLevel V D k C

theorem segmentTower.ticket (V : ZFCModel.{0}) : relativeTicket V (fun X s => segmentTower V X (s 0)) := by
  unfold segmentTower
  have ord : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
    relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | exact ord | apply stageTower.bounded | apply stageLevel.bounded |
    apply stageLevel.ticket | apply stageRegular.ticket | apply relativeTicket.imp |
    apply relativeTicket.each | apply relativeTicket.inside | apply relativeTicket.mem |
    apply relativeTicket.both

theorem segmentTower.rank (h : Inaccessible V κ) (v : levels V κ H) :
    segmentTower V (V.app H κ) V.omega := by
  intro α a o w r D _ d
  have b := stageLevel.root h v o a
  obtain ⟨L,l⟩ := v.restrict h.1.1 b
  have t := rowLimit.card (stageRegular.rank h v a o r).1 l w
  rw [stageLevel.identify h v b d,v.agree l h.1.1 (below_top b) (at_top _ _)]
  refine ⟨t.tower,?_⟩
  intro k m p
  have e := ordinal_in_actual_rank o l (at_top _ _) p m
  refine ⟨e,?_⟩
  intro C _ c
  rw [stageLevel.identify h v (h.1.1.1 _ b _ e) c,v.agree l h.1.1 (below_top b) (below_top e)]
  exact ⟨column_level l e,t.level e⟩

end IU13B2.Dyadic.InternalTree.Loom
