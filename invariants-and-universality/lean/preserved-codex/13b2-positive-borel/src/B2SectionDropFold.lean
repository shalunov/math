import B2SectionDropBefore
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

include s₃ kw nw mw lt ar u₁ u₂ a₀' in
theorem stagePreparation.fixedFold
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (me : V.mem μ η)
    (ww : Inaccessible V (V.app e ℓ)) (bn : V.mem (V.app e ℓ) (V.app α n))
    (on₀ : V.mem E (V.app L n)) (ln : stageLevel V (V.app L n) (V.app e ℓ) E)
    (z₀ : V.mem Z₀ Y) (loc : V.app e Z₀ = E) (inside : V.mem Z₀ s₁.B)
    (d₁ : representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t₀)
    (t₁ : stageChart V (V.app Q n) Z t₀) :
    ∃ Y' U' W' E', protectedFold V (V.app L n) (V.app j (V.app D k)) (V.app D n)
      (V.app Q n) T' g₁ Z t₀ ℓ (V.app R n) Y Z₀ Y' U' W' E' ∧ V.app W' Z₀ = Z₀ ∧
      ∀ x, V.mem x Y' → V.app E' x = V.app g₁ (V.app W' x) := by
  obtain ⟨mem,st⟩ := s₃.nextTransfer kw nw mw lt ar u₁ u₂ a₀' h v x o bw me
  have d := a₀'.data
  have g := d.level.ordinalSub d.ordinal d.selected.source.trans d.bounded _ me
  have r := (a₀'.after _ (d.lower.width g)).2
  rw [← r] at ww bn ln
  have qr := s₃.margin h v x o bw kw nw lt ar
  obtain ⟨Q',Y',U',W',E',f₀,z,a⟩ := qr.strictFold d.selected.high a₀'.span.returnMap d₁.inside
    d₁.level t₁ d₁.read mem ww bn st
  have p₀ := s₃.collapsed.copy.placed.tree
  have w := p₀.diagram.ranks _ nw _ (s₃.collapsed.original.1.2.1 _ nw).1 _ bn
  have y := (p₀.towers h v x nw).unique w ww.1.1 f₀.high f₀.level on₀ ln
  have s := d.lower.bridge.target _ inside
  obtain rfl := a₀'.pullRank u₂.graph.target z₀ f₀.descent.rank s (y.trans loc.symm)
  exact ⟨_,_,_,_,f₀,z,a⟩

end IU13B2.Dyadic.InternalTree.Loom
