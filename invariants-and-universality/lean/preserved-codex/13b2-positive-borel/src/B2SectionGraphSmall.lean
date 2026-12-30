import B2SectionGraphChosen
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


theorem stagePreparation.sectionSmall (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (nw : V.mem n V.omega) : V.isTrans (V.app Q n) ∧ Count V (V.app Q n) := by
  have m := s₃.collapsed.copy.placed
  have l := s₃.small.2 _ nw
  rw [m.read nw] at l
  have ft := m.hull.trans (m.nodes nw) (m.tree.diagram.ranks _ nw)
  exact ⟨l.2.2,chartCount.subset (m.hull.count (m.nodes nw)) (ft _ l.1)⟩

variable {s₁ : returnData V} {C g₁ : V.obj}

theorem sameLower.fixesSmall (r : sameLower s₁ X B b Y N e C μ ℓ η A' T' p i' g₁)
    (c : chartSmall V E) (tx : V.isTrans E) (w : V.mem V.omega E)
    (m : V.sub E C) (td : V.isTrans D) (q : Count V D) :
    ∀ x, V.mem x D → V.app i' x = x := by
  intro x xm
  have s' := c.contains td q
  obtain ⟨ρ,u,a⟩ := V.onto_of_small q ⟨_,xm⟩
  have y := c.map (V.refl_bound _) (tx _ w) u s'.1
  have z := r.data.lower.bridge
  rw [r.before _ (m _ (s'.1 _ xm))]
  exact (chartCountableFixed z.arrow z.source z.target (m _ w) (m _ s'.2) (m _ y) u a td).2 _ xm

theorem stageMediator.clipped (v : stageMediator V Q Y D u π e)
    (c : clipLaw V D V.omega) (l : regularClosure V D V.omega)
    (d : V.mem η Y) (o : V.Ordinal η) (wg : widthGuard V Y V.omega η)
    (m : V.mem B Y) (h : stageLevel V Y η B) (q : V.mem Q B) :
    ∃ r, V.mem r B ∧ clipGraph V Q B u r := by
  have x := v.graph.inside.1
  have t := v.graph.target
  obtain ⟨R,a,b⟩ := (v.regular l).2.2.2.2.2 _ x
  refine v.clip c l.1 _ d o wg _ m h _ q _ x _ a ⟨v.graph.arrow.1.1,?_⟩
  intro z zm
  have i := v.graph.arrow.1.2 _ zm
  exact ⟨(b _ i.1).mpr ⟨_,t _ v.graph.small.1 _ zm,i.2⟩,i.2⟩

end IU13B2.Dyadic.InternalTree.Loom
