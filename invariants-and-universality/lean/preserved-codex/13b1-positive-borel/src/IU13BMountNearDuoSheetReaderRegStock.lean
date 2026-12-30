import IU13BMountNearDuoSheetReaderInitialLedger
import IU13BMountNearDuoSheetReaderPairRanks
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
def RegStock (N : ZFCModel.{0}) (U δ : N.obj) :=
  ∀ z, N.mem z δ → RankInaccessibleAt N U z → ∀ A, N.mem A U → WideRank N U z A →
    ∀ τ, N.mem τ z → ∃ H, N.mem H A ∧ ∃ I, N.mem I A ∧
      RegisterAt N A τ H I ∧ Register N U τ H I

theorem regStock_code (δ : Nat) :
    Scope.codesIn (fun N U r => RegStock N U (r δ)) := by
  exact Scope.changeCode (Scope.ciBall δ (Scope.ciImp (native_rank_inaccessible_code 0)
    (Scope.ciAll (Scope.ciImp (wide_code 1 0)
    (Scope.ciBall 1 (Scope.ciBex 1 (Scope.ciBex 2
      (Scope.ciAnd (registerAt_code 3 2 1 0) (register_code 2 1 0))))))))) (fun _ _ _ => Iff.rfl)

theorem ground_regStock (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    RegStock M (M.app V μ) δ := by
  have tr := v.trans o (at_top _ _)
  have sub := v.mono o (at_top _ _) dm
  rw [v.agree lev o (below_top dm) (at_top _ _)] at sub
  intro z zd ina A _ wa τ tz
  have cut := actual_inaccessible inc lev tr sub zd ina
  obtain ⟨F,st⟩ := lev.restrict inc.1.1 zd
  have zm := o.1 _ dm _ zd
  have eq := ((wide_iff o v (at_top _ _)).mp wa).2.trans (v.agree st o (below_top zm) (at_top _ _))
  subst A
  obtain ⟨H,I,r,s,ra⟩ := records cut st tz
  exact ⟨H,ra.2.1.2.1,I,ra.2.1.2.2,ra,register_on_rank cut st tz r s o v (below_top zm)⟩

theorem stage_regStock (now : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (room : StageRoom M δ θ μ V X) : RegStock M X δ := by
  have dx := now.kit.stock.dx
  have h := (transport_local (regStock_code 0) now.cut.arrow now.cut.source now.cut.target 0
    (fun _ => δ) dx (fun _ _ => dx)).mp (ground_regStock a₁.inc a₁.stages room.cm.1.1 room.lev room.dm)
  rwa [now.fix] at h
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

