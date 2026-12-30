import B2SectionDropLink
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


variable {s₁ : returnData V} {C C' M₁ M₂ : V.obj}

theorem stagePreparation.compressedStep
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j)
    (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
    (l₀ : s₁.base C μ ℓ) (cm : V.mem C X) (cm' : V.mem s₁.B Y) (im : V.mem s₁.I Y)
    (em : V.mem η X) (oη : V.Ordinal η) (we : widthGuard V X V.omega η) (le : stageLevel V X η C)
    (img : V.app j (V.app c C) = V.app e s₁.B)
    (labels : V.mem (V.app e s₁.I) A)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I))
    (vn : V.mem ν κ) (r₁ : V.mem V.omega ν) (r₂ : V.Cofinality ν ν)
    (mx : V.mem ν μ) (l₁ : V.sub (V.app H ν) X) (l₂ : V.sub (V.app H ν) Y)
    (me : V.mem μ η)
    (ww : Inaccessible V (V.app e ℓ)) (bn : V.mem (V.app e ℓ) (V.app α n))
    (om : V.mem E (V.app L m)) (lm : stageLevel V (V.app L m) (V.app e ℓ) E)
    (on₀ : V.mem E (V.app L n)) (ln : stageLevel V (V.app L n) (V.app e ℓ) E)
    (agree : ∀ z, V.mem z C → V.app j (V.app c z) = V.app e (V.app s₁.f z)) :
    ∃ Z₀ Y' U' E', V.app e Z₀ = E ∧ V.mem Y' Y ∧
      stageMediator V (V.app Q n) Y' (V.app D n) U' (V.app R n) E' ∧
      V.sub (V.app H ν) Y' ∧ V.sub (V.app H ν) Z₀ ∧
      linkedReading V Y (V.app Q m) (V.app R m) v₀ e Y' (V.app Q n) (V.app R n) U' E' Z₀ ℓ ∧
      ∃ σ, V.mem σ Y ∧ V.Map σ ℓ Y' ∧ V.Onto σ ℓ Y' := by
  obtain ⟨b,A',T',p,i',g₁,Z,t,eq,r,d₁,_⟩ := s₃.successorSegment h v x o bw kw nw mw lt a
    u₁ u₂ l₀ cm cm' im em oη we le img labels d agree
  obtain ⟨wy,wg,Z₀,z₀,low,loc,inside,lb⟩ := s₃.issuerSupport kw nw mw lt a u₂ r h v x o bw
    me ww bn om lm on₀ ln
  obtain ⟨t₁,cover⟩ := s₃.readyFold kw nw mw lt a u₁ u₂ r eq labels h v x o bw d
    vn r₁ r₂ mx l₁ l₂ me wy wg z₀ low inside lb d₁
  obtain ⟨Y',U',W',E',sr,_,_⟩ := s₃.fixedFold kw nw mw lt a u₁ u₂ r h v x o bw me ww bn on₀ ln
    z₀ loc inside d₁ t₁
  have wb := l₀.width (le.ordinalSub oη r.data.selected.source.trans em _ me)
  have lr := s₃.link nw mw u₂ r z₀ low inside wy wb sr
  have t₂ := sr.descent.descent
  obtain ⟨σ,_,mσ,aσ,oσ⟩ := t₂.roster
  exact ⟨_,_,_,_,loc,t₂.drop,sr.chart,fun _ z => t₂.chart.cover _ (cover _ z),
    cover,lr,_,mσ,aσ,oσ⟩

end IU13B2.Dyadic.InternalTree.Loom
