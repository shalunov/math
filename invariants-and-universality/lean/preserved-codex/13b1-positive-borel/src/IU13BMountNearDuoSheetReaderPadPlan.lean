import IU13BMountNearDuoSheetReaderPadded
import IU13BMountNearDuoSheetReaderGuardRanks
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

structure PadPlan (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table : M.obj) : Prop where
  cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
    (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g)
  tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g)
  useAt : ∀ d u R μ V X f h₀, ∀ r₁ : Loom.GStarRound M, ∀ i,
    PadData e₁ Γ νH Catalog Table (M.app V μ) →
    Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i → StageRoom M δ θ μ V X →
    Padded p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i

theorem plan_pad (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (linked : Attached e₁) (pref : Preferred p₀ I₀ E₀)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ)) :
    ∃ Catalog Table, PadPlan p₀ I₀ E₀ Γ Catalog Table := by
  obtain ⟨Catalog,cat⟩ := a₁.move_graph ht (below_top (below_top a₁.high))
  obtain ⟨Table,tbl⟩ := a₁.move_graph p₀.guard.bound p₀.guard.above
  exact ⟨Catalog,Table,cat,tbl,fun _ _ _ _ _ _ _ _ _ _ data now room =>
    padded names wood sv agree present tree empty stable rank gap linked pref cf dt data now room⟩

theorem PadPlan.load (plan : PadPlan p₀ I₀ E₀ Γ Catalog Table) (tr : M.isTrans Z)
    (keep : M.mem (roomData e₁ Γ νH Catalog Table U) Z) :
    M.mem U Z ∧ PadData e₁ Γ νH Catalog Table Z := by
  have e := (ordered_parts tr (ordered_parts tr (ordered_parts tr keep).1).2).2
  obtain ⟨gx,um⟩ := ordered_parts tr (ordered_parts tr (ordered_parts tr e).2).2
  exact ⟨um,plan.cat,plan.tbl,gx,U,keep⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
