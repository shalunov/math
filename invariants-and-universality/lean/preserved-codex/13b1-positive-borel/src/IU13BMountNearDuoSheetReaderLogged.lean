import IU13BMountNearDuoSheetReaderRunSystem
import IU13BMountNearDuoSheetReaderFeedClock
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

def LoggedRun (M : ZFCModel.{0}) (Clock K D left right z U : M.obj) :=
  ∃ a, BeginInput M left right z a ∧ PlayLog M Clock K D z a U

theorem code_run (ok : DefaultEmpty M) (Clock K D left right : M.obj) (z U : Nat) :
    CodeWith M (fun s => LoggedRun M Clock K D left right (s z) (s U)) := by
  unfold LoggedRun BeginInput
  apply CodeWith.some
  apply CodeWith.both
  · playcode ok
  exact code_play_log ok Clock K D (z+1) 0 (U+1)

include sys
theorem RunSystem.log (ok : DefaultEmpty M) (z : M.obj) :
    ∃ U, LoggedRun M Clock K D left right z U := by
  have init : ∃ a, BeginInput M left right z a := by
    by_cases t : M.mem M.empty z
    · exact ⟨right,.inl ⟨t,rfl⟩⟩
    exact ⟨left,.inr ⟨t,rfl⟩⟩
  obtain ⟨a,h⟩ := init
  obtain ⟨ad,start,_⟩ := sys.initial h
  obtain ⟨U,run,_⟩ := sys.book.play ok ad start z
  exact ⟨U,a,h,run⟩

theorem RunSystem.valid (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U) :
    ∀ n, M.mem n M.omega → StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n) := by
  obtain ⟨_,init,log⟩ := run
  exact sys.book.valid ok (sys.initial init).2.1 log
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

