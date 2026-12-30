import IU13BMountNearDuoSheetReaderLegalReply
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
def LegalRows (p₀ : Policy e₁ Clock νH) (μ₀ V₀ f₀ d₀ u₀ R₀ : M.obj) (r₂ : Loom.GStarRound M)
    (P' P f Catalog Table Γ A d x p L ρ : M.obj) :=
  ∃ β C B, PairRanks M δ d P' P L ρ β C B ∧
    ∃ X, M.Map X r₂.k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
      M.mem (M.ordered (M.ordered r₂.s r₂.t) X) (M.app f Tree) ∧
      Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Tree) r₂.k X r₂.u (M.app f νL) ∧
      Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Tree) r₂.k X r₂.u (M.app f νH) ∧
      LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Table) (M.app f Tree) r₂.k X (M.app f νH)
        (M.succ (M.app f νH)) x d (M.app e₁.payload x) (M.succ r₂.k) ∧
      ∀ y, M.mem y δ → ∃ ξ w, Returned e₁ f Catalog r₂.k r₂.s r₂.t X d x y ξ w ∧
        LegalReply p₀ μ₀ V₀ f₀ d₀ u₀ R₀ r₂ P' P f C B β d w ξ x p


theorem legal_rows (sv : RuleSeven e₁) (linked : Attached e₁) (stable : Stable a₁)
    (base : FirstMount p₀ I₀ E₀ μ₀ V₀ f₀ P' d₀ u₀ R₀ i)
    (kw : M.mem r₂.k M.omega) (full : AcrossRanks a₁ (M.succ r₂.k) p Witness.query)
    (book : Booked e₁ f₀ r₂ i) (cut : Shorter e₁ r₂.k r₂.u i x)
    (codes : M.sub (M.app f a₁.codes) a₁.codes)
    (init : EvenRows e₁ P' P f Catalog Table Γ νH r₂.k r₂.s r₂.t A r₂.u i x p L ρ) :
    LegalRows p₀ μ₀ V₀ f₀ d₀ u₀ R₀ r₂ P' P f Catalog Table Γ A i x p L ρ := by
  obtain ⟨β,C,B,ranks,X,vm,sub,node,lo,hi,record,go⟩ := init
  refine ⟨β,C,B,ranks,X,vm,sub,node,lo,hi,record,?_⟩
  obtain ⟨_,_,_,_,_,_,cx,_⟩ := ranks
  intro y yd
  obtain ⟨ξ,v,ans,prev⟩ := go _ yd
  exact ⟨ξ,v,ans,legal_reply sv linked stable base kw full book cut cx codes ans prev⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
