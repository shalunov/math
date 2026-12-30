import IU13BMountNearDuoSheetReaderRight
import IU13BMountNearDuoSheetReaderRootTest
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

def ShiftStretch (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty)
    (f Ht q d g : M.obj) :=
  Scope.OriginalStretch M Ht M.empty (M.app f a₁.var) (M.app f (M.app W M.omega)) q d
    (M.app f (M.power a₁.PP)) (M.app f (Frame.child M)) (M.app f (Frame.masks M))
    (M.app f a₁.enc) (M.app f a₁.main) (M.app f δ) g

theorem applies (law : Right e₁ E₀ P f)
    (step : Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀)
    (bp : M.mem β P) (sp : M.mem (M.succ β) P) (gp : M.mem g P) (hp : M.mem H P)
    (db : M.mem (M.app f δ) β)
    (test : Tested M P M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) r₂.u (M.succ β) g H) :
    ShiftStretch a₁ f H (M.succ r₂.k) k₀ g := by
  have now := step.step.next
  obtain ⟨_,kw,_,_,ar,_⟩ := now.legal
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨t,tu,⟨_,_,bound⟩,keep⟩ :=
    law _ now.accepted _ step.below _ sw _ (M.laws.infinity.1.2 _ sw) rfl step.issued ar
      _ bp _ sp _ gp _ hp rfl db test
  obtain ⟨_,_,_,_,_,_,_,_,_,_,gm,_⟩ := test
  refine ⟨t,tu,?_,bound⟩
  intro i iq
  obtain ⟨x,_,ix,_,_,holds⟩ := keep _ iq
  rwa [map_at gm ix]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
