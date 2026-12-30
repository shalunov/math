import IU13BMountNearDuoSheetReaderWordSource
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
def EvenStep (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R μ V X f h₀ P F : M.obj)
    (r₁ : Loom.GStarRound M) (i β C B x p v ξ N g h : M.obj) :=
  ∃ ρ L Y j l t A, M.mem ρ δ ∧ M.mem β ρ ∧ M.mem ξ ρ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem l C ∧ M.mem t C ∧ M.mem A C ∧
    M.mem v L ∧ Encloses M P M.omega ρ L ∧ RelativeMap M C B Y j i ρ L l t ∧
    Diagram M P M.omega C B Y j i ρ L l t ∧
    Landed M X P C Y j i ρ (M.app F (M.app W δ)) l t L N g ∧
    M.mem v (M.app j A) ∧ M.mem v (M.app g A) ∧
    Link M (M.app F a₁.codes) i (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) A ∧
    Passage p₀ I₀ E₀ d u R (M.app V μ) X N f h g h₀ r₁ i ∧
    Returns e₁ d u R (M.app V μ) N h (M.app W d) ∧ StageRoom M δ θ μ V N ∧
    M.mem v (M.app g (M.app (M.app f W) i)) ∧
    BothReplies p₀ h g r₁ i v ξ ∧ AgreementTests M P δ C i j L ρ ξ 

def IssuedStep (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d u R μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i z N g h v ξ : M.obj) :=
  ∃ P F A β C B, WordSource p₀ I₀ E₀ Γ Catalog Table X f h₀ r₁ i P F A β C B ∧
  ∃ p, AcrossRanks a₁ (M.succ r₁.k) p Witness.query ∧
  ∃ x, Shorter e₁ r₁.k r₁.u i x ∧ Entered e₁ F i r₁.k x ∧
  ∃ H, M.Map H r₁.k (M.app F Γ) ∧ M.sub A H ∧
    M.mem (M.ordered (M.ordered r₁.s r₁.t) H) (M.app F Tree) ∧
    Live M M.empty M.omega (M.app F Tower) (M.app F a₁.sats) (M.app F e₁.lang)
      (M.app F e₁.payload) (M.app F Tree) r₁.k H r₁.u (M.app F νL) ∧
    Live M M.empty M.omega (M.app F Tower) (M.app F a₁.sats) (M.app F e₁.lang)
      (M.app F e₁.payload) (M.app F Tree) r₁.k H r₁.u (M.app F νH) ∧
    LowerRecord M M.empty M.omega (M.app F Tower) (M.app F a₁.sats) (M.app F e₁.lang)
      (M.app F e₁.payload) (M.app F Table) (M.app F Tree) r₁.k H (M.app F νH)
      (M.succ (M.app F νH)) x i (M.app e₁.payload x) (M.succ r₁.k) ∧
    ∃ y, M.mem z y ∧ Returned e₁ F Catalog r₁.k r₁.s r₁.t H i x y ξ v ∧
      MarkedReply e₁ r₁.k v ξ ∧ IssuedFrom p₀ I₀ E₀ Γ Catalog Table P r₁.n r₁.k r₁.s r₁.t v ξ H ∧
      EvenStep p₀ I₀ E₀ d u R μ V X f h₀ P F r₁ i β C B x p v ξ N g h
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

