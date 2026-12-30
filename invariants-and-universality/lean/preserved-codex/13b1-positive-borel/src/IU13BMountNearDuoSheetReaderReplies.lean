import IU13BMountNearDuoSheetReaderReturnsBack
import IU13BMountNearDuoSheetReaderPermitOdd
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
def Replies (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A τ w R : M.obj)
    (r₂ : Loom.GStarRound M) (i L ρ l t Catalog : M.obj) :=
  ∀ U, ∃ μ V P f,
    Expanded p₀ I₀ E₀ Γ A τ w R r₂.u L ρ l t (provisions e₁ Catalog
      (M.ordered νH (M.ordered (triple M νL) U))) μ V P f ∧
    M.mem U (M.app V μ) ∧ Returns e₁ τ w R (M.app V μ) P f L ∧
    Entered e₁ f i (M.succ r₂.k) r₂.u ∧
    (shiftedAtoms e₁ f).node r₂.u r₂.s r₂.t ∧
    ∃ x, Shorter e₁ r₂.k r₂.u i x ∧ Entered e₁ f i r₂.k x ∧
      Back e₁ f Catalog Γ νH r₂.k r₂.s r₂.t A r₂.u i x

theorem replies (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem r₂.k M.omega) (sm : M.Map r₂.s r₂.k M.two) (tm : M.Map r₂.t r₂.k M.omega)
    (book : Booked e₁ f' r₂ i) (under : Under a₁ τ) (rt₀ : e₁.atoms.node w M.empty M.empty)
    (om : M.mem M.omega ρ)
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g))
    (run : InOdd p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t) :
    Replies p₀ I₀ E₀ Γ A τ w R r₂ i L ρ l t Catalog := by
  obtain ⟨root,rt,_⟩ := (e₁.auth _ _ _).mp rt₀
  obtain ⟨mark,mt,_⟩ := (e₁.auth _ _ _).mp book.node
  intro U
  obtain ⟨μ,V,P,f,ext,ent,node,reach⟩ := run (provisions e₁ Catalog
    (M.ordered νH (M.ordered (triple M νL) U)))
  have path := reverse_cut om ext
  refine ⟨μ,V,P,f,ext,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prov,_,_,_,_,stock,gx,_⟩ := ext
  obtain ⟨keep,hx,law⟩ := permits_in_odd path.step stock gx under prov wood sv p₀.guard.gap
    p₀.guard.bound tree empty kw sm tm rt mt cat
  have twins := repeat_at_high path.step stock gx hx agree present kw book.node ent reach
  obtain ⟨x,short,xe⟩ := path.trim names stock wood hx kw book.below ent twins
  have dd : M.mem i (M.app f δ) := by rw [path.still]; exact book.below
  have cofinal := Branch.OnImage.answers law twins ent xe dd short
  exact ⟨keep,path,ent,node,x,short,xe,path.back stock cofinal rt mt sv kw⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
