import B2SegmentCopyBase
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


variable {s₁ : returnData V} {C : V.obj}

theorem returnData.edge.innerLevel (r : s₁.edge X A k w T i W p)
    (s : segmentTower V X V.omega) (a : Inaccessible V η)
    (m : V.mem η X) (ax : V.mem A X) (la : stageLevel V X η A)
    (b : V.mem w s₁.B) (o : V.Ordinal w) (c : V.mem C T) (hc : stageLevel V T w C) :
    stageTower V s₁.B ∧ V.mem C s₁.B ∧ stageLevel V s₁.B w C := by
  obtain ⟨v,u,l,p,q,y⟩ := r.2.segment r.1.arrow r.1.trans r.1.target ax m a la
  have law := (segmentTower.shift r.1.arrow r.1.trans r.1.target (r.1.trans _ m _ a.2.1)).mp s
  have h := law _ v u l p _ q y
  exact ⟨h.1,(h.2 _ b o).2 _ c hc⟩

theorem stageLevel.within (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (tx : V.isTrans B) (ty : V.isTrans (V.app j B))
    (m : V.mem B X) (l : V.mem w B) (v : V.mem C B) :
    stageLevel V B w C ↔ stageLevel V (V.app j B) (V.app j w) (V.app j C) := by
  obtain ⟨p,t,h⟩ := fixedRestrict e a b m
  have z := stageLevel.image t tx ty l v
  rwa [h _ l,h _ v] at z

theorem returnData.edge.sameLevel (r : (s₁.lower f u).edge X A k (lowered V f u w) T i W p)
    (s : segmentTower V X V.omega) (a : Inaccessible V η)
    (m : V.mem η X) (ax : V.mem A X) (la : stageLevel V X η A)
    (e : Elementary V Q N u) (tq : V.isTrans Q) (tn : V.isTrans N)
    (bf : V.mem (V.app f s₁.B) Q) (tx : V.isTrans (V.app f s₁.B))
    (l : V.mem (V.app f w) (V.app f s₁.B)) (y : V.mem (V.app f C) (V.app f s₁.B))
    (cl : stageLevel V (V.app f s₁.B) (V.app f w) (V.app f C))
    (o : V.Ordinal (lowered V f u w))
    (z : V.mem Z T) (hz : stageLevel V T (lowered V f u w) Z) :
    lowered V f u C = Z := by
  have b := (e.mem_iff (tq _ bf _ l) bf).mpr l
  have v := (e.mem_iff (tq _ bf _ y) bf).mpr y
  have g := (stageLevel.within e tq tn tx r.2.target bf l y).mp cl
  obtain ⟨d,k₀,t⟩ := r.innerLevel s a m ax la b o z hz
  exact d.unique b o v g k₀ t

end IU13B2.Dyadic.InternalTree.Loom
