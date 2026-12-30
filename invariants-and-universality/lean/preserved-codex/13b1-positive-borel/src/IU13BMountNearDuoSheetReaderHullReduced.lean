import IU13BMountNearDuoSheetReaderHullDiagram
import IU13BMountNearDuoSheetReaderHullDrop
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}

variable {π : M.obj}
structure Reduced (M : ZFCModel.{0}) (L O J F Y R I X A B f π : M.obj) : Prop where
  frame : Counted M X A B f
  models : M.mem L A
  arrows : M.mem J A
  target : M.mem Y A
  scores : M.mem R A
  roster : M.Map (M.app f L) M.omega (M.app f Y)
  tree : OriginalTreeDiagram M (M.app f L) O (M.app f J) (M.app f F)
  origin : Elementary M (M.app (M.app f L) M.empty) (M.app L M.empty) π
  undo : ∀ x, M.mem x A → M.mem x (M.app L M.empty) → M.app π (M.app f x) = x
  rank : ∀ i, M.mem i M.omega → M.sub (M.app (M.app f L) i) B
  small : ∀ i, M.mem i M.omega → Count M (M.app (M.app f L) i)
  inhabited : ∀ i, M.mem i M.omega → ∃ x, M.mem x (M.app (M.app f L) i)
  descent : Current.EvenDrop M (M.app f L) O (M.app f J) I (M.app f R)
  triangle : ∀ i, M.mem i M.omega → M.app (M.app f L) i = M.app f (M.app L i)
  transfer : ∀ i j g, M.mem i M.omega → M.mem j M.omega → StageArrow M J i j g →
    M.mem g A ∧ StageArrow M (M.app f J) i j (M.app f g) ∧
    ∀ x, M.mem x A → M.mem x (M.app L i) → M.app (M.app f g) (M.app f x) = M.app f (M.app g x)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

