import B2ChartPredecessor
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


/-- Actual short arrows, or padding. The precondition on the label model
    is about the support tuples, not a lifting condition on embeddings. -/
def chartStep (V : ZFCModel.{0}) (X Z Y j : V.obj) :=
  (Y = X ∧ ∀ x, V.mem x X → V.app j x = x) ∨
    ∃ a : issuedEdge V X Y j, seedClosed V a.κ X ∧ V.sub a.I Z

theorem chartStep.span (p : chartStep V X Z Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (m : V.Map j X Y) :
    NominalSpan V X Y j Z := by
  rcases p with ⟨rfl,h⟩|⟨e,c,i⟩
  · exact fun x w => .inl ⟨x,w,h x w⟩
  intro x w
  rcases (e.literalSpan a b m c).2.2.1 x w with d|⟨g,s,u,v,t,r,z⟩
  · exact .inl d
  exact .inr ⟨g,s,u,i _ v,t,r,z⟩

structure chartTree (V : ZFCModel.{0}) (L I J U F : V.obj) : Prop where
  levels : V.Map L V.omega U
  orig : OriginalTreeDiagram V L I J F
  forward : chartForward V I
  trans : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k
  pred : ∀ n, V.mem n V.omega → ∃ k, chartPred V I k n
  edges : ∀ n k j, V.mem n V.omega → chartPred V I k n → StageArrow V J k (V.succ n) j →
    chartStep V (V.app L k) (V.app L n) (V.app L (V.succ n)) j

/-- A recursion on the prescribed order. It knows neither the ambient
    hull nor its collapse. At k=n the two occurrences read the same row. -/
structure chartRecursion (V : ZFCModel.{0}) (L L' I J J' π C : V.obj) : Prop where
  domain : ∃ B, V.Map C V.omega B
  maps : ∀ n, V.mem n V.omega → V.Map (V.app C n) (V.app L n) (V.app L' n)
  start : V.app C V.empty = π
  next : ∀ n k i j, V.mem n V.omega → chartPred V I k n →
    StageArrow V J k (V.succ n) i → StageArrow V J' k (V.succ n) j →
      chartComputation V (V.app L n) i j (V.app C k) (V.app C n) (V.app C (V.succ n))

theorem chartTree.total (d : chartTree V L I J U F) (nw : V.mem n V.omega)
    (p : chartPred V I k n) :
    ∃ j, StageArrow V J k (V.succ n) j :=
  d.orig.arrow _ _ (p.early d.forward nw).1 (V.laws.infinity.1.2 _ nw) (.inr p.1)


end IU13B2.Dyadic.InternalTree.Loom
