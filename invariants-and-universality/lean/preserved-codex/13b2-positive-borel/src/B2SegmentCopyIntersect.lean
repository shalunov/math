import B2SegmentCopyReady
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


def sharedRank (V : ZFCModel.{0}) (X Y w : V.obj) :=
  ∃ C, V.mem C X ∧ V.mem C Y ∧ stageLevel V X w C ∧ stageLevel V Y w C

theorem sharedRank.ticket (V : ZFCModel.{0}) (x y w : Nat) :
    relativeTicket V (fun _ s => sharedRank V (s x) (s y) (s w)) := by
  unfold sharedRank
  repeat' first | apply stageLevel.bounded | apply relativeTicket.hit |
    apply relativeTicket.mem | apply relativeTicket.both

theorem sharedRank.across (r : sharedRank V X T w) (o : V.Ordinal w)
    (s₁ : segmentTower V T V.omega) (s₂ : segmentTower V T' V.omega)
    (e : V.mem η T) (p : V.Ordinal η) (y : V.mem V.omega η) (h : stageRegular V T η)
    (e' : V.mem κ T') (p' : V.Ordinal κ) (y' : V.mem V.omega κ) (h' : stageRegular V T' κ)
    (a : V.mem B T) (q : stageLevel V T η B)
    (b : V.mem B T') (q' : stageLevel V T' κ B)
    (t : V.mem w B) (d : V.isTrans T') (g : stageTower V T') :
    sharedRank V X T' w := by
  obtain ⟨C,c,m,l,z⟩ := r
  obtain ⟨u,v⟩ := s₁ _ e p y h _ a q
  obtain ⟨x,i⟩ := (v _ t o).2 _ m z
  obtain ⟨D,y₀,r₀,_⟩ := g _ (d _ b _ t) o
  obtain ⟨x',i'⟩ := ((s₂ _ e' p' y' h' _ b q').2 _ t o).2 _ y₀ r₀
  have eq := u.unique t o x i x' i'
  subst D
  exact ⟨C,c,y₀,l,r₀⟩

theorem returnCut.segment (s₁ : returnCut V A k w i I K E F W q B f L j)
    (e : Elementary V X T i) (x : V.isTrans X) (t : V.isTrans T)
    (a : V.mem A X) (m : V.mem η X) (o : Inaccessible V η)
    (l : stageLevel V X η A) :
    V.mem (V.app i η) T ∧ V.Ordinal (V.app i η) ∧ V.mem V.omega (V.app i η) ∧
      stageRegular V T (V.app i η) ∧ V.mem B T ∧ stageLevel V T (V.app i η) B := by
  rw [s₁.image]
  exact ⟨(e.1.2 _ m).1,e.map_ordinal t m o.1.1,e.ordinal_sub_image x t m o.1.1 _ o.2.1,
    (stageRegular.shift e x t m).mp (stageRegular.ofRegular o.2.2.1 X),
    (e.1.2 _ a).1,(stageLevel.image e x t m a).mp l⟩

end IU13B2.Dyadic.InternalTree.Loom
