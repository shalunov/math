import IU13BMountNearDuoSheetReaderExceeds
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

theorem rises (m : AtCut e₁ d r₁.u R Z P f)
    (ud : M.atPair e₁.atoms.domain r₁.u d)
    (o : Data p₀ I₀ E₀ Z) (tape : M.mem p₀.book.Tape Z)
    (dx : M.mem δ Z) (lt : M.mem ξ (M.app f d))
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂) :
    ∃ d', M.atPair (M.app f e₁.atoms.domain) r₂.u d' ∧
      M.mem d' (M.app f δ) ∧ M.Ordinal d' ∧ M.mem (M.app f d) d' ∧ M.mem ξ d' := by
  obtain ⟨_,d',dom,up⟩ := exceeds_previous m ud o tape step
  have dm := image_map m.arrow m.source m.target m.types dx m.dom e₁.dm
  have bd := (pair_domain dm dom).2
  have ord := ord_mem (image_ordinal m.arrow m.source m.target dx a₁.inc.1.1) bd
  exact ⟨d',dom,bd,ord,up,ord.1 _ up _ lt⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
