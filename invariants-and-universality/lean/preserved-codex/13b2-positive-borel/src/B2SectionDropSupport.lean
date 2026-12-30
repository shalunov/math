import B2SectionDropIssuer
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

include s₃ kw nw mw lt ar u₂ a₀' in
theorem stagePreparation.issuerSupport
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (me : V.mem μ η)
    (ww : Inaccessible V (V.app e ℓ)) (bn : V.mem (V.app e ℓ) (V.app α n))
    (om : V.mem E (V.app L m)) (lm : stageLevel V (V.app L m) (V.app e ℓ) E)
    (on₀ : V.mem E (V.app L n)) (ln : stageLevel V (V.app L n) (V.app e ℓ) E) :
    V.mem ℓ Y ∧ widthGuard V Y V.omega ℓ ∧ ∃ Z₀, V.mem Z₀ Y ∧ stageLevel V Y ℓ Z₀ ∧
      V.app e Z₀ = E ∧ V.mem Z₀ s₁.B ∧ V.sub s₁.I Z₀ := by
  have d := a₀'.data
  have g := d.level.ordinalSub d.ordinal d.selected.source.trans d.bounded _ me
  have w := u₂.graph.target _ d.target _ (d.lower.width g)
  have jm := (u₂.lift.1.2 _ w).1
  obtain ⟨p,q⟩ := (s₃.segmentBelow h v x o bw mw jm ww.1.1).2 _ om lm
  have rm := s₃.segmentClosureAt h v x bw mw
  obtain ⟨wc,Z₀,y,z,s₄⟩ := u₂.namedLevel rm w d.lower.ordinal ww p q
  have z₁ := s₃.firstRank h v x o bw kw nw lt ar bn ww.1.1 on₀ ln
  rw [← s₄] at z₁
  have zz := a₀'.oldLevel me y u₂.graph.target z₁.1 z₁.2
  have clip := u₂.clip (s₃.clipAt h v x o bw mw) rm.1
  exact ⟨w,wc,_,y,z,s₄,zz,clip.seeds u₂.graph.target w d.lower.ordinal wc y z
    d.selected.names d.lower.labels⟩

end IU13B2.Dyadic.InternalTree.Loom
