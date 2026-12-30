import IU13BMountNearDuoSheetReaderEvenReply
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
def EvenRows (e₁ : Equipped a₁ Tree Subtype High Cap)
    (P' P f Catalog Table Γ νH k s t A u d x p L ρ : M.obj) :=
  ∃ β C B, PairRanks M δ d P' P L ρ β C B ∧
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
        EvenReply e₁ P' P f C B β d w u k x p


theorem even_rows (law : Offers M P M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Table) (M.app f Catalog) (M.app f Tree) r₂.k
      (M.app f νH) (M.succ (M.app f νH)) (M.app f νL) (triple M (M.app f νL))
      (M.succ r₂.k) (M.succ (M.succ r₂.k)) δ (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain)
      (M.app f e₁.atoms.arity) (M.app f Γ) (M.app f a₁.codes) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)))
    (linked : Attached e₁) (path : Returns e₁ τ w R Z P f L) (tx : M.mem Tree Z)
    (stock : Cut.LocalStock M P) (kw : M.mem r₂.k M.omega)
    (book : Booked e₁ f' r₂ i) (cut : Shorter e₁ r₂.k r₂.u i x)
    (full : AcrossRanks a₁ (M.succ r₂.k) p Witness.query)
    (dst : LocalStage M P') (src : LocalStage M P)
    (choice : Los.Selects M P' i) (large : Sheltered M P' δ) (small : Sheltered M P δ)
    (lx : M.mem L P') (reg : M.sub ρ L) (td : M.mem τ i)
    (xe : Entered e₁ f i r₂.k x)
    (init : BookRows e₁ P' P f Catalog Table Γ νH r₂.k r₂.s r₂.t A r₂.u i x p L ρ) :
    EvenRows e₁ P' P f Catalog Table Γ νH r₂.k r₂.s r₂.t A r₂.u i x p L ρ := by
  obtain ⟨β,C,B,ranks,X,vm,sub,node,lo,hi,record,go⟩ := init
  refine ⟨β,C,B,ranks,X,vm,sub,node,lo,hi,record,?_⟩
  have r := ranks
  obtain ⟨db,_,bd,_,ia,cl,_,au,_,ra,_,_,bu,_,rb⟩ := r
  intro y yd
  obtain ⟨ξ,v,ans,_⟩ := go _ yd
  have iss := issue_odd law path.step tx db bd ia au ra bu rb xe vm node record ans
  exact ⟨ξ,v,ans,even_reply dst src choice large small ranks lx reg td linked path kw book cut full cl stock iss⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
