import IU13BMountNearDuoSheetReaderResponding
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
theorem inacc_set (cut : Inaccessible M z) (lev : levels M z F) (tz : M.mem τ z) :
    ∃ C, M.mem C (M.app F z) ∧ ∀ i, M.mem i τ → (M.mem i C ↔ Inaccessible M i) := by
  obtain ⟨C,c⟩ := M.cut τ (M.env (M.app F z))
    (fun v => RankInaccessibleAt M (v 1) (v 0)) (by
      unfold RankInaccessibleAt RankCofinalAt RankPowerAt
      sets16410)
  change ∀ i, M.mem i C ↔ M.mem i τ ∧ RankInaccessibleAt M (M.app F z) i at c
  refine ⟨C,Rule5.rank_subset_mem lev (lev.ordinals cut.1.1 (at_top _ _) _ tz)
    (fun _ m => ((c _).mp m).1),?_⟩
  intro i it
  have iz := cut.1.1.1 _ tz _ it
  obtain ⟨J,h⟩ := lev.restrict cut.1.1 iz
  have inc := lev.mono cut.1.1 (at_top _ _) iz
  rw [lev.agree h cut.1.1 (below_top iz) (at_top _ _)] at inc
  exact (c _).trans ((and_iff_right it).trans
    ⟨actual_inaccessible cut lev (lev.trans cut.1.1 (at_top _ _)) (fun _ h => h) iz,
      fun a => native_rank_inaccessible_true a h inc⟩)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
