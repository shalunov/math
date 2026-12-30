import B2SectionLocalBook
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


variable {C J' : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (h : Inaccessible V κ) (v₁ : levels V κ H) (x₁ : V.app L V.empty = V.app H κ)
variable (b₁ : Inaccessible V β) (bw : V.mem V.omega β)
variable (k₀ : V.mem k V.omega) (m₀ : V.mem m V.omega)
variable (d₁ : rootBoundedIssuer V L J W β G₁ k m j C B N μ ℓ J' K η E)
include s₃ h v₁ x₁ b₁ bw k₀ m₀ d₁ in
theorem stagePreparation.restrictIssuer (aa : V.sub G₁ A) :
    oldRestriction V A W (V.app D k) (V.app D m) (V.app L k) (V.app L (V.succ m)) j
      k m C B N μ ℓ J' K η ∧ V.mem ℓ (V.app α (V.succ m)) := by
  have r := d₁.record
  have l := s₃.rootBounded h v₁ x₁ k₀ d₁.cap
  have t := s₃.rootBounded h v₁ x₁ m₀ d₁.book
  have u := s₃.rootBounded h v₁ x₁ m₀ d₁.source
  have y := s₃.rootBounded h v₁ x₁ m₀ d₁.labels
  have nw := V.laws.infinity.1.2 _ m₀
  have p := (s₃.segmentBelow h v₁ x₁ b₁.1.1 bw nw (s₃.rootBounded h v₁ x₁ nw d₁.newCap) d₁.high.1.1).1
  obtain ⟨z,e⟩ := (s₃.segmentBelow h v₁ x₁ b₁.1.1 bw k₀ l r.height).2 _ r.early.1 r.rank
  have g := r.guard.smaller (s₃.collapsed.copy.placed.tree.diagram.ranks _ k₀ _ (s₃.full.2 _ k₀).1)
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := r.data
  exact ⟨⟨r.core,⟨aa _ a₁,aa _ a₂,aa _ a₃,aa _ a₄,aa _ a₅,aa _ a₆,aa _ a₇,aa _ a₈⟩,
    ⟨z,l⟩,⟨t,u,(s₃.full.2 _ m₀).2.2 _ t _ r.core.width,y⟩,r.height,g,e,r.bound,r.prior,
    r.image,r.graph,r.span⟩,p⟩

end IU13B2.Dyadic.InternalTree.Loom
