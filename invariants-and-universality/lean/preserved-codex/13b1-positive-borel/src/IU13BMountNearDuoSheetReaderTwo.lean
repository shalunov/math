import IU13BMountNearDuoSheetReaderContinue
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
def TwoStage (p₀ : Policy e₁ Clock νH) (r₁ : Loom.GStarRound M)
    (I₀ E₀ h₀ P₀ f₀ z d x ξ w p : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P₀ ∧ M.mem Y P₀ ∧ M.mem j P₀ ∧ M.mem R (M.app F z) ∧
    M.mem w L ∧ M.mem w (M.app j R) ∧ Derived.Bridge M z F Y j d ρ L l t ∧
    Link M (M.app f₀ a₁.codes) d (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) R ∧
    (∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) ∧
    Continues p₀ r₁ I₀ E₀ h₀ d R ξ w L ρ l t

theorem two_stage (turn : Turn p₀ h₀ r₁) (active : M.mem (ready M h₀) I₀)
    (pref : Preferred p₀ I₀ E₀) (ud : M.atPair e₁.atoms.domain r₁.u d)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n (M.app W d))
    (pair : BothTurns p₀ r₁ h₀ P' f' z d x ξ w p) :
    TwoStage p₀ r₁ I₀ E₀ h₀ P' f' z d x ξ w p := by
  obtain ⟨F,r,L,Y,j,l,t,R,lev,zr,rd,lu,yu,ju,rx,wl,wj,br,decl,ok,prog⟩ := pair
  have rolls := roll turn pref active prog ok
  exact ⟨F,r,L,Y,j,l,t,R,lev,zr,rd,lu,yu,ju,rx,wl,wj,br,decl,ok,
    rolls.continues turn ud past wl⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
