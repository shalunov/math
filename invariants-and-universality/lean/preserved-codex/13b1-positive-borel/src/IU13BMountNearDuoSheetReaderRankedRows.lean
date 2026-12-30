import IU13BMountNearDuoSheetReaderIssueOdd
import IU13BMountNearDuoSheetReaderHitAt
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
def RankedRows (e₁ : Equipped a₁ Tree Subtype High Cap)
    (P' P f Catalog Table Γ νH k s t A u d x p : M.obj) :=
  ∃ β C B, M.mem d β ∧ M.mem β δ ∧ RankInaccessibleAt M P β ∧
    M.mem C P' ∧ M.mem C P ∧ WideRank M P' β C ∧ WideRank M P β C ∧
    M.mem B P' ∧ M.mem B P ∧ WideRank M P' d B ∧ WideRank M P d B ∧
    ∃ X, M.Map X k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
      M.mem (M.ordered (M.ordered s t) X) (M.app f Tree) ∧
      Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) ∧
      Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νH) ∧
      LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Table) (M.app f Tree) k X (M.app f νH)
        (M.succ (M.app f νH)) x d (M.app e₁.payload x) (M.succ k) ∧
      ∀ y, M.mem y δ → ∃ ξ w, Returned e₁ f Catalog k s t X d x y ξ w ∧
        Issue M P M.omega δ C B β d w (M.app f a₁.codes) (M.succ (M.succ k))
          p (M.app a₁.enc M.empty) (key a₁ (M.succ k)) (M.app e₁.payload x)

theorem ranked_rows (law : Offers M P M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Table) (M.app f Catalog) (M.app f Tree) k
      (M.app f νH) (M.succ (M.app f νH)) (M.app f νL) (triple M (M.app f νL))
      (M.succ k) (M.succ (M.succ k)) δ (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain)
      (M.app f e₁.atoms.arity) (M.app f Γ) (M.app f a₁.codes) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)))
    (m₀ : AtCut e₁ τ w R Z P f) (tx : M.mem Tree Z)
    (comm : Common M δ d P' P) (xe : Entered e₁ f d k x)
    (matched : Matched e₁ f Catalog Table Γ νH k s t A u d x) :
    RankedRows e₁ P' P f Catalog Table Γ νH k s t A u d x p := by
  obtain ⟨β,C,B,db,bd,ia,ax,au,rx,ra,bx,bu,ry,rb⟩ := comm
  obtain ⟨X,vm,sub,node,lo,hi,record,go⟩ := matched
  refine ⟨β,C,B,db,bd,ia,ax,au,rx,ra,bx,bu,ry,rb,X,vm,sub,node,lo,hi,record,?_⟩
  intro y yd
  obtain ⟨ξ,v,ans⟩ := go _ yd
  exact ⟨ξ,v,ans,issue_odd law m₀ tx db bd ia au ra bu rb xe vm node record ans⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
