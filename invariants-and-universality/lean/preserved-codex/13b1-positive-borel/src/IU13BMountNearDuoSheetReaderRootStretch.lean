import IU13BMountNearDuoSheetReaderApplies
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

def RootStretch (e₁ : Equipped a₁ Tree Subtype High Cap) (f P : M.obj)
    (r₂ : Loom.GStarRound M) (k₀ : M.obj) :=
  r₂.k = M.empty → ∃ g Ht, M.mem g P ∧ M.mem Ht P ∧
    Tested M P M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) r₂.u (M.succ (M.app f νL)) g Ht ∧
    Slots M M.empty (M.app f Tree) M.empty M.empty (M.app f νL) g ∧
    ShiftStretch a₁ f Ht (M.succ r₂.k) k₀ g

theorem root_stretch (m : AtCut e₁ d u R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (rank : AllRanks e₁ L E₀)
    (play : Following p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀) :
    RootStretch e₁ f P r₂ k₀ := by
  intro zero
  obtain ⟨g,Ht,gp,hp,sp,test,slots⟩ := root_tested m stock.toResources play.empty zero
  exact ⟨g,Ht,gp,hp,test,slots,applies (right_at m stock rank) play.growth
    (m.arrow.1.2 _ stock.low).1 sp gp hp ((m.arrow.mem_iff stock.dx stock.low).mpr a₁.high) test⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
