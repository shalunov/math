import B2SectionDropCount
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
variable (lt : V.atPair I k n) (ar : StageArrow V J k n j)
variable (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
variable (a₀' : sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁)
variable (eq : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z))
variable (names : V.mem (V.app e s₁.I) A)

include s₃ kw nw mw lt ar u₁ u₂ a₀' eq names in

theorem stagePreparation.readyFold
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I))
    (vn : V.mem ν κ) (r₁ : V.mem V.omega ν) (r₂ : V.Cofinality ν ν)
    (mx : V.mem ν μ) (l₁ : V.sub (V.app H ν) X) (l₂ : V.sub (V.app H ν) Y)
    (me : V.mem μ η)
    (wy : V.mem ℓ Y) (wg : widthGuard V Y V.omega ℓ)
    (z₀ : V.mem Z₀ Y) (low : stageLevel V Y ℓ Z₀)
    (inside : V.mem Z₀ s₁.B) (lb : V.sub s₁.I Z₀)
    (d₁ : representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t₀) :
    stageChart V (V.app Q n) Z t₀ ∧ V.sub (V.app H ν) Z₀ := by
  have a := a₀'.data
  have l := a.lower
  have mu := a.ordinal.1 _ me _ mx
  have nu := l.ordinal.1 _ l.smaller _ mx
  have cx := a.level.includeRank a.ordinal mu l₁ v h.1.1 vn
  have cy := low.includeRank l.ordinal nu l₂ v h.1.1 vn
  obtain ⟨W',v₁⟩ := v.restrict h.1.1 vn
  have vw := v.agree v₁ h.1.1 (below_top vn) (at_top _ _)
  refine ⟨?_,cy⟩
  rw [vw] at cx cy
  have zi := l.bridge.target _ inside
  have bb : V.sub (V.app W' ν) s₁.B := fun _ z => zi _ (cy _ z)
  have qm := cy _ ((chartSmall.regular r₁ r₂ v₁).contains (s₃.sectionSmall mw).1
      (s₃.sectionSmall mw).2).2
  have hit := s₃.internalLabels kw nw mw lt ar u₁ u₂ a₀' eq names h v x o bw d
    v₁ r₁ r₂ cx bb wy l.ordinal wg z₀ low qm lb zi d₁
  exact s₃.countInside kw nw lt ar a₀' h v x o bw v₁ r₁ r₂ bb d₁ hit

end IU13B2.Dyadic.InternalTree.Loom
