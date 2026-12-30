import IU13BMountNearDuoSheetReaderFirstMount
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
variable {μ₀ V₀ f₀ d₀ u₀ R₀ : M.obj}
def LegalReply (p₀ : Policy e₁ Clock νH) (μ₀ V₀ f₀ d₀ u₀ R₀ : M.obj) (r₂ : Loom.GStarRound M)
    (X P f C B β d w ξ x p : M.obj) :=
  ∃ ρ L Y j l t R N g h, M.mem ρ δ ∧ M.mem β ρ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem l C ∧ M.mem t C ∧ M.mem R C ∧
    M.mem w L ∧ RelativeMap M C B Y j d ρ L l t ∧
    Diagram M P M.omega C B Y j d ρ L l t ∧
    Landed M X P C Y j d ρ (M.app f (M.app W δ)) l t L N g ∧
    M.mem w (M.app j R) ∧ M.mem w (M.app g R) ∧
    AtCut e₁ d₀ u₀ R₀ (M.app V₀ μ₀) N h ∧
    (∀ y, M.mem y (M.app V₀ μ₀) → M.app h y = M.app g (M.app f₀ y)) ∧
    BothReplies p₀ h g r₂ d w ξ ∧
    Link M (M.app f a₁.codes) d (M.succ (M.succ r₂.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)) (M.app e₁.payload x) R ∧
    M.sub R (M.app W δ) ∧ ∀ v, M.mem v R → M.atPair e₁.atoms.subtype v r₂.u ∧
      WitnessedReply e₁ r₂.u d x r₂.k p v

theorem legal_reply (sv : RuleSeven e₁) (linked : Attached e₁) (stable : Stable a₁)
    (base : FirstMount p₀ I₀ E₀ μ₀ V₀ f₀ X d₀ u₀ R₀ d)
    (kw : M.mem r₂.k M.omega) (full : AcrossRanks a₁ (M.succ r₂.k) p Witness.query)
    (book : Booked e₁ f₀ r₂ d) (cut : Shorter e₁ r₂.k r₂.u d x)
    (cx : M.mem C X) (sub : M.sub (M.app f a₁.codes) a₁.codes)
    (ans : Returned e₁ f Catalog r₂.k r₂.s r₂.t A d x y ξ w)
    (prev : EvenReply e₁ X P f C B β d w r₂.u r₂.k x p) :
    LegalReply p₀ μ₀ V₀ f₀ d₀ u₀ R₀ r₂ X P f C B β d w ξ x p := by
  obtain ⟨ρ,L,Y,j,l,t,R,N,g,rd,br,lp,yp,jp,lc,tc,rc,wl,arrow,di,land,wj,wg,link,rest⟩ := prev
  obtain ⟨h,m,comp⟩ := join_cut base.step base.cm base.lev base.dm base.di base.oi
    land.arrow land.trans land.fixed
  have rx := base.step.target _ cx _ rc
  have ok := relay_legal base.step m comp land.arrow rx base.rank base.codes base.stock base.filter
    base.fix base.under sv linked stable kw full book cut link sub ans wg
  exact ⟨ρ,L,Y,j,l,t,R,N,g,h,rd,br,lp,yp,jp,lc,tc,rc,wl,arrow,di,land,wj,wg,m,comp,ok,link,rest⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
