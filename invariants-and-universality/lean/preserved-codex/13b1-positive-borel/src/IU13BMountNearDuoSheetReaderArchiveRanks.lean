import IU13BMountNearDuoSheetReaderHasArchive
import IU13BMountNearDuoSheetReaderTrackedRanks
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
def ArchiveRanks (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Γ νH : M.obj) :=
  ∃ Sub H C, ∃ e : Equipped a₁ Tree Sub H C, ExactNames e ∧ ∃ p : Policy e Clock νH, ∃ I₀ E₀ L,
    AllRanks e L E₀ ∧
    OrderedPolicy p I₀ Γ ∧ Preferred p I₀ E₀ ∧ (∀ u, M.mem u E₀ → Placed e u) ∧
    FirstRound p I₀ E₀ ∧ (∃ Catalog Table, ArchivePlan p I₀ E₀ Γ Catalog Table ∧ HasArchive p I₀ E₀ Γ Catalog Table) ∧
    (∀ h r, Turn p h r → M.mem (ready M h) I₀ → Everywhere e r.u) ∧
    Transfers p I₀ E₀ Γ ∧ Advances p I₀ E₀ Γ

theorem archive_ranks (wood : Woodin M δ) (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (init : TrackedRanks a₁ Tree Clock Γ νH) : ArchiveRanks a₁ Tree Clock Γ νH := by
  obtain ⟨s,h,b,e,names,p,I₀,E₀,L,rank,ord,pref,accept,first,⟨Catalog,Table,plan,st⟩,exactly,tr,ad⟩ := init
  have pp : ArchivePlan p I₀ E₀ Γ Catalog Table := ⟨plan,fun _ _ _ _ _ _ _ _ _ _ data now past nz => by
    obtain ⟨pad,sel⟩ := plan.run _ _ _ _ _ _ _ _ _ _ data now
    exact ⟨archive_pad names wood ord.seven stable rank gap ord.connected pref cf dt data now past nz pad,
      archive_odd now past sel⟩⟩
  exact ⟨s,h,b,e,names,p,I₀,E₀,L,rank,ord,pref,accept,first,
    ⟨Catalog,Table,pp,has_archive pp st⟩,exactly,tr,ad⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

