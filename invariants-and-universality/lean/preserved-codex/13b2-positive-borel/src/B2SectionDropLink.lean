import B2SectionDropAgree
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


structure linkedReading (V : ZFCModel.{0}) (Y Q R v e Y' Q' R' u c Z ℓ : V.obj) : Prop where
  oldSet : V.mem Z Y
  newSet : V.mem Z Y'
  oldLevel : stageLevel V Y ℓ Z
  newLevel : stageLevel V Y' ℓ Z
  oldWidth : V.mem ℓ Y
  newWidth : V.mem ℓ Y'
  levelMatch : V.app e Z = V.app c Z
  widthMatch : V.app e ℓ = V.app c ℓ
  point : ∀ x, V.mem x Z → V.app e x = V.app c x
  forward : sameReading V Q R v Q' R' u Z ℓ
  reverse : sameReading V Q' R' u Q R v Z ℓ

variable {s₁ : returnData V} {C g₁ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
variable (lt : V.atPair I k n) (ar : StageArrow V J k n j)
variable (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
variable (a₀' : sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁)

include s₃ nw mw u₂ a₀' in
theorem stagePreparation.link
    (z₀ : V.mem Z₀ Y) (low : stageLevel V Y ℓ Z₀)
    (inside : V.mem Z₀ s₁.B) (wy : V.mem ℓ Y) (wb : V.mem ℓ s₁.B)
    (p₀ : protectedFold V (V.app L n) (V.app j (V.app D k)) (V.app D n)
      (V.app Q n) T' g₁ Z t₀ ℓ (V.app R n) Y Z₀ Y' U' W' E') :
    linkedReading V Y (V.app Q m) (V.app R m) v₀ e Y' (V.app Q n) (V.app R n) U' E' Z₀ ℓ := by
  have y := p₀.descent.descent.width
  have c₀ := (a₀'.after _ inside).2.symm.trans p₀.image.symm
  have w := (a₀'.after _ wb).2.symm.trans p₀.width.symm
  have s₀' := a₀'.data.lower.bridge.target _ inside
  have b : ∀ x, V.mem x Z₀ → V.app e x = V.app E' x :=
    fun _ z => (a₀'.after _ (s₀' _ z)).2.symm.trans (p₀.pointwise _ z).symm
  exact ⟨z₀,p₀.member,low,p₀.low,wy,y,c₀,w,b,
    s₃.agreement mw nw u₂ p₀.chart p₀.member y b c₀ w,
    s₃.agreement nw mw p₀.chart u₂ z₀ wy (fun _ z => (b _ z).symm) c₀.symm w.symm⟩

end IU13B2.Dyadic.InternalTree.Loom
