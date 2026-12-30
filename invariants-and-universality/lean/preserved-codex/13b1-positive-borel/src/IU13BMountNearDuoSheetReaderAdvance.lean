import IU13BMountNearDuoSheetReaderTurn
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
structure Continued (p₀ : Policy e₁ Clock νH) (I₀ E₀ h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f P w flag want b y : M.obj) (r₂ : Loom.GStarRound M) : Prop where
  prior : Taken p₀ h₀ r₁ f P w flag want b y
  next : ImageTurn p₀ I₀ E₀ f y r₂
  date : r₂.n = M.succ r₁.n

theorem continue_game (turn : Turn p₀ h₀ r₁) (pref : Preferred p₀ I₀ E₀)
    (active : M.mem (ready M h₀) I₀) (pick : Pick M Clock r₁.n flag want)
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v)
    (m : AtCut e₁ d r₁.u R Z P f) (rows : ActRows p₀ h₀ r₁ Z) (o : Data p₀ I₀ E₀ Z)
    (hit : M.mem w (M.app f R))
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w))
    (taken : Taken p₀ h₀ r₁ f P w flag want b y) :
    ∃ r₂ : Loom.GStarRound M, Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂ := by
  have act := retained turn pref active pick ok m rows o.d19 hit leg taken
  obtain ⟨r₂,second⟩ := next_turn m.arrow m.source m.target o pref taken.choice.hist act
  have len := image_map m.arrow m.source m.target o.d18 o.d2 o.d12 p₀.scheme.mount.len
  exact ⟨r₂,taken,second,second.date.trans (map_at len taken.choice.length)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
