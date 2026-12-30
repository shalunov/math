import IU13BMountNearDuoSheetReaderMatchRoute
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable {X' m' : M.obj}
variable (clk : HistoryMark.GStarBinaryClock M Clock)
include clk
theorem zero_early (h : j = M.empty ∨ j = M.succ M.empty)
    (iw : M.mem i M.omega) :
    j ≠ M.app Clock (M.succ i) ∧ j ≠ M.succ (M.app Clock (M.succ i)) := by
  have ew := M.laws.infinity.1.1
  have sw := M.laws.infinity.1.2 _ iw
  have w := (clk.1.2 _ sw).1
  have x : M.app Clock M.empty ≠ M.app Clock (M.succ i) :=
    fun e => no_start M i (clock_at clk sw ew e).symm
  have y := clock_separate clk sw ew
  have z := clock_separate clk ew sw
  have v : M.succ (M.app Clock M.empty) ≠ M.succ (M.app Clock (M.succ i)) :=
    fun e => x (same_date (clk.1.2 _ ew).1 w e)
  rw [clk.2.1] at x y z v
  rcases h with rfl|rfl
  · exact ⟨x,y⟩
  exact ⟨Ne.symm z,v⟩

theorem Route.unique (a : Route M Clock Z U G j X m f) (b : Route M Clock Z U G j X' m' f') :
    X = X' ∧ m = m' ∧ f = f' := by
  rcases a with ⟨e,rfl,rfl,id⟩|⟨i,iw,one⟩ <;> rcases b with ⟨h,rfl,rfl,id'⟩|⟨k,kw,two⟩
  · exact ⟨rfl,rfl,id.unique id'⟩
  · rcases two with ⟨a,_⟩|⟨a,_⟩
    · exact ((zero_early clk e kw).1 a).elim
    exact ((zero_early clk e kw).2 a).elim
  · rcases one with ⟨a,_⟩|⟨a,_⟩
    · exact ((zero_early clk h iw).1 a).elim
    exact ((zero_early clk h iw).2 a).elim
  have sw := M.laws.infinity.1.2 _ iw
  have tw := M.laws.infinity.1.2 _ kw
  rcases one with ⟨rfl,a⟩|⟨rfl,a⟩ <;> rcases two with ⟨eq,b⟩|⟨eq,b⟩
  · obtain rfl := same_date iw kw (clock_at clk tw sw eq)
    exact a.unique b
  · exact (clock_separate clk tw sw eq).elim
  · exact (clock_separate clk sw tw eq.symm).elim
  obtain rfl := same_date iw kw (clock_at clk tw sw (same_date (clk.1.2 _ sw).1 (clk.1.2 _ tw).1 eq))
  exact a.unique b
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

