import B2FoldTruthThrough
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


def foldCap (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ k, V.mem k X → V.Ordinal k → widthGuard V X w k →
    ∃ Q, V.mem Q X ∧ stageLevel V X k Q ∧ V.isTrans Q ∧ V.sub k Q ∧
      ∃ p, V.mem p X ∧ V.Map p Q k ∧ foldInj V p

theorem foldCap.ticket (V : ZFCModel.{0}) : relativeTicket V (fun X s => foldCap V X (s 0)) := by
  unfold foldCap Sets.isTrans
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply widthGuard.ticket | apply stageLevel.ticket | apply foldInj.ticket |
    apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.imp |
    apply relativeTicket.both | apply relativeTicket.inside | 
    apply relativeTicket.some

theorem foldCap.rank (h : Inaccessible V η) (v : levels V η H) :
    foldCap V (V.app H η) V.omega := by
  intro k m o r
  have t := widthGuard.up h v o m r
  have w := stageLevel.root h v o m
  obtain ⟨L,l⟩ := v.restrict h.1.1 w
  have e := inaccessible_rank_enumeration t l
  rw [← v.agree l h.1.1 (below_top w) (at_top _ _)] at e
  obtain ⟨f,u,_,a⟩ := e
  obtain ⟨S,d⟩ := V.relate (V.app H k) k (V.env f)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel (V.app H k) k S (fun x y => V.atPair f y x) at d
  obtain ⟨p,b,y⟩ := select d (by
    intro x z
    obtain ⟨c,q,rfl⟩ := a _ z
    exact ⟨c,q,(u.2 _ q).2⟩)
  have q := column_level v w
  refine ⟨_,q,stageLevel.rank h v w,v.trans h.1.1 (below_top w),v.ordinals h.1.1 (below_top w),
    p,rank_map_mem h v q m b,b,(foldInj.iff b).mpr ?_⟩
  intro x z l₁ l₂ eq
  exact (map_at u (y _ l₁)).symm.trans ((congrArg (V.app f) eq).trans (map_at u (y _ l₂)))

end IU13B2.Dyadic.InternalTree.Loom
