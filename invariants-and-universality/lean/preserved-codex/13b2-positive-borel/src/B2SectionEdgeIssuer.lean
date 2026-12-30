import B2SectionEdgeUniform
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


structure internalIssuer (V : ZFCModel.{0})
    (L W G₁ k m j C B N μ ℓ J' K η E : V.obj) : Prop where
  record : oldRestriction V G₁ W (V.app L k) (V.app L m) (V.app L k) (V.app L (V.succ m))
    j k m C B N μ ℓ J' K η
  height : V.Ordinal ℓ
  high : widthGuard V (V.app L m) V.omega ℓ
  oldLevel : V.mem E (V.app L m) ∧ stageLevel V (V.app L m) ℓ E
  newLevel : V.mem E (V.app L (V.succ m)) ∧ stageLevel V (V.app L (V.succ m)) ℓ E
  support : V.atPair W m E

variable {C J' : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (h : Inaccessible V κ) (v₁ : levels V κ H) (x₁ : V.app L V.empty = V.app H κ)
variable (b₁ : V.Ordinal β) (bw : V.mem V.omega β)
variable (k₀ : V.mem k V.omega) (m₀ : V.mem m V.omega)
variable (d₁ : internalIssuer V L W G₁ k m j C B N μ ℓ J' K η E)
variable (aa₁ : V.sub G₁ A)
variable (bound : ∀ n z, V.mem n V.omega → V.mem z G₁ → V.mem z (V.app L n) → rootBound V L J β n z)
include s₃ h v₁ x₁ b₁ bw k₀ m₀ d₁ aa₁ bound in
theorem stagePreparation.relativeRecord (pred : chartPred V I k m) (ar : StageArrow V J k (V.succ m) j) :
    oldRestriction V A W (V.app D k) (V.app D m) (V.app L k) (V.app L (V.succ m)) j
      k m C B N μ ℓ J' K η ∧ V.mem ℓ (V.app α (V.succ m)) := by
  have r := d₁.record
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := r.data
  have inside {n z} (w : V.mem n V.omega) (m : V.mem z G₁) (l : V.mem z (V.app L n)) :=
    s₃.rootBounded h v₁ x₁ w (bound _ _ w m l)
  have l := inside k₀ a₈ r.early.2
  have t := inside m₀ a₂ r.late.1
  have nw := V.laws.infinity.1.2 _ m₀
  have lm := (s₃.collapsed.copy.placed.tree.diagram.admissible _ _ _ k₀ nw
    (.inr pred.1) ar)
  have p := (s₃.segmentBelow h v₁ x₁ b₁ bw nw
    (inside nw a₅ (by
      have e := (lm.1.2 _ r.early.1).1
      rw [r.image] at e
      exact s₃.collapsed.copy.placed.tree.diagram.ranks _ nw _ e _ r.core.width)) d₁.height).1
  obtain ⟨z,e⟩ := (s₃.segmentBelow h v₁ x₁ b₁ bw k₀ l r.height).2 _ r.early.1 r.rank
  have g := r.guard.smaller (s₃.collapsed.copy.placed.tree.diagram.ranks _ k₀ _ (s₃.full.2 _ k₀).1)
  exact ⟨⟨r.core,⟨aa₁ _ a₁,aa₁ _ a₂,aa₁ _ a₃,aa₁ _ a₄,aa₁ _ a₅,aa₁ _ a₆,aa₁ _ a₇,aa₁ _ a₈⟩,
    ⟨z,l⟩,⟨t,inside m₀ a₃ r.late.2.1,(s₃.full.2 _ m₀).2.2 _ t _ r.core.width,
      inside m₀ a₆ r.late.2.2.2⟩,r.height,g,e,r.bound,r.prior,r.image,r.graph,r.span⟩,p⟩

end IU13B2.Dyadic.InternalTree.Loom
