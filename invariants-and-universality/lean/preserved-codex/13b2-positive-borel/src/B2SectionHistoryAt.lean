import B2SectionHistoryState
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


def readAt (V : ZFCModel.{0}) (w B Q D R n Y u e : V.obj) :=
  ∃ q d p, V.atPair Q n q ∧ V.atPair D n d ∧ V.atPair R n p ∧ readState V w B q d p Y u e

theorem readAt.definable (V : ZFCModel.{0}) (w b q d r n y u e : Nat) :
    V.D (fun s => readAt V (s w) (s b) (s q) (s d) (s r) (s n) (s y) (s u) (s e)) := by
  unfold readAt
  repeat' first | apply readState.definable | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem stagePreparation.readAtCode (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (nw : V.mem n V.omega) :
    readAt V V.omega B Q D R n Y u e ↔
      V.sub B Y ∧ stageMediator V (V.app Q n) Y (V.app D n) u (V.app R n) e := by
  have h := s₃.collapsed.copy
  have q := (s₃.small.2 _ nw).1
  rw [h.placed.read nw] at q
  have r := (h.nodes _ nw).1
  obtain ⟨_,j⟩ := h.family.domain
  have sub := h.placed.hull.trans (h.placed.nodes nw) (h.placed.tree.diagram.ranks _ nw) _ q
  constructor
  · rintro ⟨_,_,_,a₀',a₁',a₂',z,tq,ty,td,p₀,p₁',m₀,m₁,l⟩
    obtain rfl := map_at s₃.small.1 a₀'
    obtain rfl := map_at s₃.full.1 a₁'
    obtain rfl := map_at j a₂'
    have t := elementary_code.mp p₀
    have a := elementary_code.mp p₁'
    refine ⟨z,⟨tq,ty,t,readSize.code.mp m₁,readSize.code.mp m₀⟩,td,a,?_⟩
    intro v g
    obtain ⟨_,_,x,y,w⟩ := l _ g
    rw [map_at t.1 x,map_at a.1 y,map_at r w]
  rintro ⟨z,p⟩
  have t := p.graph
  refine ⟨_,_,_,(s₃.small.1.2 _ nw).2,(s₃.full.1.2 _ nw).2,(j.2 _ nw).2,
    z,t.source,t.target,p.full,elementary_code.mpr t.arrow,elementary_code.mpr p.lift,
    readSize.code.mpr t.small,readSize.code.mpr t.inside,?_⟩
  intro x m
  have v := t.arrow.1.2 _ m
  exact ⟨_,_,v.2,(p.lift.1.2 _ v.1).2,(p.square _ m).symm ▸ (r.2 _ (sub _ m)).2⟩

end IU13B2.Dyadic.InternalTree.Loom
