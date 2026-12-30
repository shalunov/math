import B2SubtreeRanks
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


/-- An actual edge based on predecessor functions, with its support
    at the issuing node. The predicate on the width is used for cuts. -/
def subtreeEdge (V : ZFCModel.{0}) (X Z T i : V.obj) (ok : V.obj → Prop) : Prop :=
  ∃ δ W H κ ℓ θ R Y j, ∃ a : localMove V δ W H κ ℓ θ R Y j X,
    V.sub a.I Z ∧ ok ℓ ∧ ∃ D B q f, innerChild a D B q T f i

def subtreeStep (V : ZFCModel.{0}) (X Z T i : V.obj) : Prop :=
  chartStep V X Z T i ∨ subtreeEdge V X Z T i (fun _ => True)

theorem subtreeStep.span (p : subtreeStep V X Z T i)
    (a : V.isTrans X) (b : V.isTrans T) (m : V.Map i X T) : NominalSpan V X T i Z := by
  rcases p with c|⟨_,_,_,_,_,_,_,_,_,r,z,_,D,B,q,f,h⟩
  · exact c.span a b m
  intro x v
  rcases h.span x v with d|⟨g,s,u,w,t,r',l⟩
  · exact .inl d
  exact .inr ⟨g,s,u,z _ w,t,r',l⟩

def subtreeMoves (V : ZFCModel.{0}) (L I J Q : V.obj) :=
  ∀ n k j, V.mem n V.omega → chartPred V I k n → StageArrow V J k (V.succ n) j →
    fixedMove V Q (V.app L k) (V.app L n) (V.app L (V.succ n)) j ∨
    subtreeEdge V (V.app L k) (V.app L n) (V.app L (V.succ n)) j (fun ℓ => V.mem ℓ Q)

structure subtree (V : ZFCModel.{0}) (L I J U F : V.obj) : Prop
    extends fixedFrame V L I J U F where
  edges : ∀ n k j, V.mem n V.omega → chartPred V I k n → StageArrow V J k (V.succ n) j →
    subtreeStep V (V.app L k) (V.app L n) (V.app L (V.succ n)) j

theorem subtree.total (d : subtree V L I J U F) (nw : V.mem n V.omega)
    (p : chartPred V I k n) :
    ∃ j, StageArrow V J k (V.succ n) j :=
  d.diagram.arrow _ _ (p.early d.forward nw).1 (V.laws.infinity.1.2 _ nw) (.inr p.1)

end IU13B2.Dyadic.InternalTree.Loom
