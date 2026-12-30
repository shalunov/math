import IU13BMountNearDuoSheetReaderNested
import IU13BMountNearDuoSheetReaderOriginal
import IU13BMountNearDuoSheetReaderAll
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

structure Grows (p₀ : Policy e₁ Clock νH) (I₀ E₀ h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f P d ξ w flag want b y : M.obj) (r₂ : Loom.GStarRound M) (k₀ : M.obj) : Prop where
  step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂
  issued : M.atPair (M.app f e₁.atoms.domain) r₂.u k₀
  below : M.mem k₀ (M.app f δ)
  ordinal : M.Ordinal k₀
  older : M.mem (M.app f d) k₀
  newer : M.mem ξ k₀
  fixed : Keeps M (M.app p₀.book.Tape h₀) (M.app (M.app f p₀.book.Tape) y) r₁.n f
  low : Past M (M.app (M.app f p₀.book.Tape) y) r₂.n (M.app (M.app f W) k₀)
  ref : OriginalRef p₀ h₀ r₁ f w b y r₂

theorem growth (m : AtCut e₁ d r₁.u R Z P f) (turn : Turn p₀ h₀ r₁)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (o : Data p₀ I₀ E₀ Z)
    (tape : M.mem p₀.book.Tape Z) (dx : M.mem δ Z) (wx : M.mem W Z)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n (M.app W d))
    (lt : M.mem ξ (M.app f d)) (hit : M.mem w (M.app f (M.app W d)))
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂) :
    ∃ k₀, Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀ := by
  obtain ⟨i,nxt,bd,ord,old,new⟩ := rises m ud o tape dx lt step
  obtain ⟨keep,sm⟩ := past_step m wx turn tape step past hit
  exact ⟨i,step,nxt,bd,ord,old,new,keep,sm.larger (above_map m dx wx bd old),
    original_ref m turn o tape step past⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
