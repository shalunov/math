import B2StrictCopyReal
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

theorem stagePreparation.selected
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j)
    (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
    (l₀ : s₁.base C μ ℓ) (cm : V.mem C X) (cm' : V.mem s₁.B Y) (im : V.mem s₁.I Y)
    (em : V.mem η X) (oη : V.Ordinal η) (we : widthGuard V X V.omega η) (le : stageLevel V X η C)
    (agree : V.app e (V.app s₁.f s₁.K) = V.app j (V.app c s₁.K)) :
    ∃ b, selectedSupport V X (V.app j (V.app D k)) b s₁.K Y (V.app D m) e s₁.I ℓ ∧
      ∀ z, V.mem z X → V.app b z = V.app j (V.app c z) := by
  have d := s₃.collapsed.copy.placed.tree.diagram
  have old := d.admissible _ _ _ kw nw (.inr lt) a
  obtain ⟨l,el,y⟩ := fixedRestrict old (d.ranks _ kw) (d.ranks _ nw) (s₃.full.2 _ kw).1
  obtain ⟨b,q,r⟩ := actual_elementary_composition u₁.lift el
  have j₀ (z) (p : V.mem z X) : V.app b z = V.app j (V.app c z) :=
    (r _ p).trans (y _ (u₁.lift.1.2 _ p).1)
  have sx := (s₃.strictAt h v x o bw kw).pull
    (innerEmbedding.ofFull u₁.lift u₁.graph.target u₁.full) u₁.graph.inside.1
  have g := u₁.generators (s₃.generatorsAt h v x o bw kw)
  have ty := u₂.graph.target
  have sy := u₂.regular (s₃.segmentClosureAt h v x bw mw)
  have km := sx.trans _ cm _ l₀.bridge.small
  refine ⟨b,⟨sx,s₃.strictImage h v x o bw kw nw lt a,q,km,
    sx.smallLabels g em oη we cm le l₀.bridge.small,?_,sy.lists ty,u₂.full,u₂.lift,im,l₀.labels,?_⟩,j₀⟩
  · intro f z t l
    obtain ⟨_,_,p⟩ := (l₀.tuples _).mp z
    obtain ⟨_,_,rfl⟩ := p.1 _ l
    exact ⟨_,_,rfl⟩
  intro a z
  rw [j₀ _ km,← agree]
  exact (u₂.lift.mem_iff (ty _ im _ z)
    (ty _ cm' _ (l₀.bridge.arrow.1.2 _ l₀.bridge.small).1)).mpr (l₀.bridge.cover _ z)

end IU13B2.Dyadic.InternalTree.Loom
