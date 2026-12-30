import IU13BMountNearDuoSheetReaderOnRank
import IU13BMountNearDuoSheetReaderInaccSet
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
def Records (M : ZFCModel.{0}) (z F τ H C : M.obj) :=
  levels M τ H ∧ (∀ i, M.mem i τ → (M.mem i C ↔ Inaccessible M i)) ∧
    RegisterAt M (M.app F z) τ H C

theorem records (cut : Inaccessible M z) (lev : levels M z F) (tz : M.mem τ z) :
    ∃ H C, Records M z F τ H C := by
  obtain ⟨C,cz,c⟩ := inacc_set cut lev tz
  have up := fun {i} (iz : M.mem i z) => Rule5.inaccessible_succ_mem cut iz
  obtain ⟨H,h,hz,_⟩ := native_small_actual_rank_witness cut.1.1 lev
    (below_top (up (up (up (up tz)))))
    (show M.sub (M.app F (nativeRankFour M τ)) (M.app F z) from
      lev.mono cut.1.1 (at_top _ _) (up (up (up (up tz)))))
  exact ⟨H,C,h,c,lev.trans cut.1.1 (at_top _ _),⟨lev.ordinals cut.1.1 (at_top _ _) _ tz,hz,cz⟩,
    register_on_rank cut lev tz h c cut.1.1 lev (at_top _ _)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
