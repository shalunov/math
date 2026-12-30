import IU13BMountNearDuoSheetReaderResponses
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
def RoundTwo (p₀ : Policy e₁ Clock νH) (μ₀ V₀ f₀ d₀ u₀ R₀ I₀ E₀ h₀ b : M.obj) (r₂ : Loom.GStarRound M)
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
    Responses p₀ I₀ E₀ f₀ h g h₀ r₂ w d ξ ∧
    (∃ x₁ y₁, ∃ r₃ : Loom.GStarRound M, ∃ k₁,
      Ascending p₀ I₀ E₀ f₀ h g h₀ r₂ w M.one M.empty x₁ y₁ r₃ d ξ k₁ ∧
      M.atPair (M.app h p₀.first) (answered M (M.app g h₀) (shiftAnswer M g r₂ w)) (ready M y₁) ∧
      r₃.n = M.two ∧ M.app (M.app (M.app h p₀.book.Inputs) y₁) M.empty = b ∧
      M.app (M.app (M.app h p₀.book.Inputs) y₁) M.one = x₁) ∧
    Link M (M.app f a₁.codes) d (M.succ (M.succ r₂.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)) (M.app e₁.payload x) R ∧
    M.sub R (M.app W δ) ∧ ∀ v, M.mem v R → M.atPair e₁.atoms.subtype v r₂.u ∧
      WitnessedReply e₁ r₂.u d x r₂.k p v

theorem round_two (m₀ : AtCut e₁ d₀ u₀ R₀ (M.app V₀ μ₀) X f₀)
    (o : Supplies p₀ I₀ E₀ (M.app V₀ μ₀)) (pref : Preferred p₀ I₀ E₀)
    (rows : PolicyRows p₀ (M.app V₀ μ₀)) (lm : M.mem p₀.labels (M.app V₀ μ₀))
    (now : ImageTurn p₀ I₀ E₀ f₀ h₀ r₂) (book : Booked e₁ f₀ r₂ d)
    (n : r₂.n = M.one) (first : M.app (M.app (M.app f₀ p₀.book.Inputs) h₀) M.empty = b)
    (prev : LegalReply p₀ μ₀ V₀ f₀ d₀ u₀ R₀ r₂ X P f C B β d w ξ x p) :
    RoundTwo p₀ μ₀ V₀ f₀ d₀ u₀ R₀ I₀ E₀ h₀ b r₂ X P f C B β d w ξ x p := by
  obtain ⟨ρ,L,Y,j,l,t,R,N,g,h,rd,br,lp,yp,jp,lc,tc,rc,wl,arrow,di,land,wj,wg,m,comp,ok,link,rest⟩ := prev
  have act := responses m₀ m comp land.arrow o.data rows pref lm o.dx now book.image.2.1 ok
  exact ⟨ρ,L,Y,j,l,t,R,N,g,h,rd,br,lp,yp,jp,lc,tc,rc,wl,arrow,di,land,wj,wg,m,comp,ok,
    act,act.odd n first now,link,rest⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
