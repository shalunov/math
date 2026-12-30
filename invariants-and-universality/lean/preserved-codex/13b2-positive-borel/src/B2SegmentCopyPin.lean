import B2SegmentCopyInternal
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


variable {C : V.obj}

theorem foldedPosition.align (p₀ : foldedPosition V T Q Z p k N j T' C Y v r)
    (e : Elementary V T T' j) (tx : V.isTrans T) (ty : V.isTrans T')
    (z : V.mem Z T) (tz : V.isTrans Z) (t' : V.isTrans (V.app j Z))
    (s : segmentTower V T' V.omega) (d : stageTower V T')
    (m : V.mem α T') (o : V.Ordinal α) (r₀ : stageRegular V T' α)
    (y : stageLevel V T' α (V.app j Z)) (w₀ : Inaccessible V w) (w₁ : V.mem w α)
    (a : V.mem k Z) (b : V.app j k = w) (ok : V.Ordinal k)
    (l : V.mem A T') (g : stageLevel V T' w A)
    (bt : V.isTrans B) (q : V.mem B Q) (qw : V.mem W B) (qc : V.mem D B)
    (qt : V.isTrans Q) (ow : V.Ordinal W)
    (eq : ∀ x, V.mem x Q → V.app j (V.app p x) = V.app π x)
    (rd : V.app π D = A) (set : V.app u D = C)
    (pv : ∀ x, V.mem x B → V.app p x = V.app u x)
    (wk : V.app u W = k) :
    ∃ c, retainedChart V Q Y (V.app j Z) v π c W u D C ∧
      V.app v D = V.app u D ∧ V.app c C = A ∧ V.app c k = w := by
  have q₁ := qt _ q _ qw
  have q₂ := qt _ q _ qc
  obtain ⟨cm,cl,cf⟩ := p₀.retain s tx ty e z tz t' m o (o.1 _ w₁ _ w₀.2.1) r₀ y a ok
  obtain ⟨c,t,h⟩ := p₀.mediator tx ty e z t' eq
  have base := p₀.image
  rw [b] at base
  have ax := d.unique (ty _ m _ w₁) w₀.1.1 (e.1.2 _ p₀.rank).1 base l g
  have cx : V.app c C = A := by rw [h _ cm,cf,ax]
  have ck : V.app c k = w := by rw [h _ p₀.descent.width,p₀.descent.fixed,b]
  have cd := t.reflect q₂ cm (rd.trans cx.symm)
  have kw := p₀.pinned _ q₁ ((pv _ qw).trans wk)
  have dw := (stageLevel.image t.graph.arrow qt t.graph.target q₁ q₂).mpr
    (by rw [kw,cd]; exact cl)
  refine ⟨c,⟨t,q₁,ow,q₂,dw,cm,by rw [kw]; exact cl,cd,kw.trans wk.symm,?_⟩,
    cd.trans set.symm,cx,ck⟩
  intro x m₀
  have z₀ := qt _ q₂ _ m₀
  have m₁ : V.mem (V.app π x) A := by
    rw [← rd,← t.square _ q₂,← t.square _ z₀]
    exact (t.lift.mem_iff (t.graph.arrow.1.2 _ z₀).1 (t.graph.arrow.1.2 _ q₂).1).mpr
      ((t.graph.arrow.mem_iff z₀ q₂).mpr m₀)
  have bx := bt _ qc _ m₀
  exact (p₀.agrees _ z₀ (by rw [eq _ z₀,ax]; exact m₁)).trans (pv _ bx)

end IU13B2.Dyadic.InternalTree.Loom
