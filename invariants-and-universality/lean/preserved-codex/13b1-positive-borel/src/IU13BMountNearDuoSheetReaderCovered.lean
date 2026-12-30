import IU13BMountNearDuoSheetReaderCopyOutcome
import IU13BMountBankFirst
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
open IU16410.ZFCModel.Bank13B2

theorem small_subset (p : Stocked M P) (tr : M.isTrans A)
    (sm : IU13B2.Dyadic.Count M A) : M.sub A P := by
  intro x xa
  by_contra xp
  obtain ⟨D,cut⟩ := M.cut A (M.env P) (fun u => ¬ M.mem (u 0) (u 1)) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x A ∧ ¬ M.mem x P at cut
  obtain ⟨y,yd,least⟩ := M.laws.foundation _ (nonempty_set ((cut _).mpr ⟨xa,xp⟩))
  obtain ⟨ya,yp⟩ := (cut _).mp yd
  have sub := tr _ ya
  have low : M.sub y P := fun z zy => Classical.byContradiction fun bad =>
    least z zy ((cut _).mpr ⟨sub _ zy,bad⟩)
  apply yp
  by_cases ne : ∃ z, M.mem z y
  · obtain ⟨e,m,o⟩ := onto_of_small (ZFCModel.trans (sub_bound sub) sm) ne
    exact p.collect_omega low m o
  have yz : y = M.empty := M.laws.ext _ _ fun i =>
    ⟨fun h => (ne ⟨i,h⟩).elim,fun h => (M.laws.empty_spec _ h).elim⟩
  rw [yz]
  exact p.trans _ p.nat _ M.laws.infinity.1.1

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


