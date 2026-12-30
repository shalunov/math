import B2PatternLabels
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


structure labelBound (V : ZFCModel.{0}) (Q T R X W d : V.obj) : Prop where
  start : ¬V.mem V.empty X → V.mem (V.app W V.empty) Q
  level : ∀ i, V.mem i V.omega → V.mem i X → V.mem (V.app T (V.app d i)) Q
  relation : V.mem R Q

theorem oldPlayLabels.cutPositions
    (a : oldPlayLabels V L I J T R X W d) (p₀ : fixedFrame V L I J U F)
    (t : V.isTrans Q) (b : labelBound V Q T R X W d) (q : V.mem Q (V.app L V.empty))
    (iw : V.mem i V.omega) (g : StageArrow V J V.empty i j) :
    V.mem (V.app W i) (V.app j Q) := by
  have z := V.laws.infinity.1.1
  have w := p₀.root _ iw
  have e := p₀.diagram.admissible _ _ _ z iw w g
  have tr := e.map_trans (p₀.diagram.ranks _ iw) q t
  by_cases m : V.mem i X
  · obtain ⟨x,p⟩ := a.digit _ _ iw g m
    exact tr _ ((e.mem_iff x q).mpr (b.level _ iw m)) _ p
  rcases w with rfl|r
  · rw [fixedReflexive p₀.diagram z g _ q]
    exact b.start m
  have v : ¬ V.mem V.empty X := fun u => m (a.active _ _ z iw r u).1
  exact tr _ ((e.mem_iff (a.old _ z) q).mpr (b.start v)) _ (a.down _ _ _ z iw r g v m)

theorem oldPlayLabels.restrictTo {J' : V.obj}
    (a : oldPlayLabels V L I J T R X W d) (p₀ : fixedFrame V L I J U F)
    (t : V.isTrans Q) (b : labelBound V Q T R X W d)
    (p₁ : fixedFrame V L' I J' U' F') (o : fixedOver V L' I J' L J U F)
    (r : V.app L' V.empty = Q) :
    oldPlayLabels V L' I J' T R X W d := by
  subst Q
  have z := V.laws.infinity.1.1
  have w (i) (iw : V.mem i V.omega) : V.mem (V.app W i) (V.app L' i) := by
    obtain ⟨j,s⟩ := p₁.diagram.arrow _ _ z iw (p₁.root _ iw)
    obtain ⟨g,u⟩ := p₀.diagram.arrow _ _ z iw (p₀.root _ iw)
    rw [← (o.acts _ _ _ _ z iw (p₁.root _ iw) s u).1]
    exact a.cutPositions p₀ t b o.start iw u
  refine ⟨a.names,a.sizes,w,?_,?_,a.active,?_⟩
  · intro i k j iw kw lt ar im km
    obtain ⟨g,u⟩ := p₀.diagram.arrow _ _ iw kw (.inr lt)
    rw [← (o.acts _ _ _ _ iw kw (.inr lt) ar u).2 _ (w i iw)]
    exact a.down _ _ _ iw kw lt u im km
  · intro i j iw ar im
    obtain ⟨g,u⟩ := p₀.diagram.arrow _ _ z iw (p₀.root _ iw)
    have m := b.level i iw im
    rw [← (o.acts _ _ _ _ z iw (p₀.root _ iw) ar u).2 _ m]
    exact ⟨m,(a.digit _ _ iw u im).2⟩
  intro i k j j₀ iw kw lt ar e im
  obtain ⟨g,u⟩ := p₀.diagram.arrow _ _ iw kw (.inr lt)
  obtain ⟨g₀,u₀⟩ := p₀.diagram.arrow _ _ z kw (p₀.root _ kw)
  rw [← (o.acts _ _ _ _ iw kw (.inr lt) ar u).2 _ (w i iw),
    ← (o.acts _ _ _ _ z kw (p₀.root _ kw) e u₀).2 _ b.relation]
  exact ⟨b.relation,(a.continues _ _ _ _ iw kw lt u u₀ im).2⟩

end IU13B2.Dyadic.InternalTree.Loom
