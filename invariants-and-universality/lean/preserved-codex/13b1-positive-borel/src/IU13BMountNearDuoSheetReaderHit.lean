import IU13BMountNearDuoSheetReaderImageTags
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
variable {r₂ : Loom.GStarRound M}

def Hit (e₁ : Equipped a₁ Tree Subtype High Cap) (k u i c : M.obj) :=
  ∀ x, Shorter e₁ k u i x →
    M.mem (Symbol a₁ c (operand a₁ (M.succ k)) i) (M.app e₁.payload x)

theorem hit (wood : Woodin M δ) (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (m₀ : AtCut e₁ d w R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (sub : M.sub (M.app W δ) Z) (now : ImageTurn p₀ I₀ E₀ f y r₂)
    (book : Booked e₁ f r₂ i) (bd : M.mem i (M.app f δ)) (ti : M.mem τ i)
    (ia : RankInaccessibleAt M P τ) (pr : ProgramAt a₁ (M.succ r₂.k) c Require) :
    Hit e₁ r₂.k r₂.u i c := by
  have rule := image_tags wood stable rank m₀ stock sub now.legal.2.1 pr
  have px := (m₀.arrow.1.2 _ m₀.pay).1
  have entry := book.image
  have bx := (ordered_parts m₀.target (m₀.target _ px _ entry.2.2.2)).2
  have now₀ : M.mem (M.ordered c (dict a₁ (operand a₁ (M.succ r₂.k)) i)) (M.app e₁.payload r₂.u) :=
    rule _ now.accepted _ bd entry.2.1 entry.2.2.1 _ ti ia _ bx entry.2.2.2
  intro x short
  obtain ⟨c',arg,eq,iff⟩ := short.2.2.2.2.2 _ now₀
  have cc := (ordered_inj (M := M) eq).1
  subst c'
  exact iff.mpr pr.1.2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
