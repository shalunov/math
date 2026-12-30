import IU13BMountNearDuoSheetReaderFeed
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
variable (clk : HistoryMark.GStarBinaryClock M Clock)
include clk

theorem clock_before (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (le : M.mem (M.app Clock j) (M.succ (M.succ (M.app Clock i)))) :
    M.mem j (M.succ i) := by
  have oi := ord_mem M.omega_ord iw
  have oj := ord_mem M.omega_ord jw
  rcases ord_compare oi oj with sub|ij
  · rcases ord_compare oj oi with rev|ji
    · exact (M.mem_succ _ _).mpr (.inr (M.laws.ext _ _ fun _ => ⟨sub _,rev _⟩))
    exact below_top ji
  have lt := clk.2.2.2.1 _ _ iw jw ij
  rcases (M.mem_succ _ _).mp le with h|e
  · exact (not_self M _ ((ord_mem M.omega_ord (clk.1.2 _ jw).1).1 _ lt _ h)).elim
  exact (not_self M _ (e ▸ lt)).elim

theorem clock_at (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (eq : M.app Clock j = M.app Clock i) : j = i := by
  have l := clock_before clk iw jw (by rw [eq]; exact below_top (at_top _ _))
  rcases (M.mem_succ _ _).mp l with h|e
  · have eq' := clk.2.2.2.1 _ _ jw iw h
    rw [eq] at eq'
    exact (not_self M _ ((ord_mem M.omega_ord (clk.1.2 _ iw).1).1 _ eq' _ (at_top _ _))).elim
  exact e

theorem clock_separate (iw : M.mem i M.omega) (jw : M.mem j M.omega) :
    M.app Clock j ≠ M.succ (M.app Clock i) := by
  intro eq
  have l := clock_before clk iw jw (by rw [eq]; exact at_top _ _)
  rcases (M.mem_succ _ _).mp l with h|rfl
  · have lt := clk.2.2.2.1 _ _ jw iw h
    have s := (ord_mem M.omega_ord (clk.1.2 _ iw).1).1 _ lt _ (at_top M (M.app Clock j))
    rw [eq] at s
    exact not_self M _ ((ord_mem M.omega_ord (clk.1.2 _ iw).1).1 _ s _ (at_top _ _))
  have lt := at_top M (M.app Clock j)
  rw [←eq] at lt
  exact not_self M _ lt
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

