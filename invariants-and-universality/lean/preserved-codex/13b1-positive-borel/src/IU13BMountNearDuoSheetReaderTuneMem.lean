import IU13BMountNearDuoSheetReaderTuned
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
theorem tuning_mem (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty)
    (inc : Inaccessible M d) (lev : levels M d V)
    (vm : M.mem a₁.var (M.app V d)) (st : M.mem (M.app W M.omega) (M.app V d))
    (qw : M.mem q M.omega) : M.mem (tuning a₁ q) (M.app V d) := by
  have ow := Rule5.rank_omega_mem inc lev
  have num := lev.trans inc.1.1 (at_top _ _) _ ow
  have em := Rule5.rank_map_mem inc lev ow ow a₁.addr.enc
  obtain ⟨P,prod,pw,ch,ma⟩ := Rule5.derived_masks_rank inc lev
  have eq : P = a₁.PP := M.laws.ext _ _ (fun t => (prod t).trans (a₁.sy.1 t).symm)
  subst P
  have pair {x y} (xr : M.mem x (M.app V d)) (yr : M.mem y (M.app V d)) :=
    Rule5.rank_limit_closed_ordered lev inc.1.1 (Rule5.inaccessible_no_last_rank inc) xr yr
  exact pair ow (pair (num _ M.laws.infinity.1.1)
    (pair (num _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))
    (pair vm (pair st (pair pw (pair ch (pair ma (pair em (pair (num _ a₁.addr.globalNat)
    (pair (num _ qw) (num _ (M.laws.infinity.1.2 _ qw))))))))))))

theorem tuned_below (stable : Stable a₁) (dd : M.mem d δ) (inc : Inaccessible M d)
    (qw : M.mem q M.omega) : M.mem (tuning a₁ q) (M.app W d) := by
  obtain ⟨V,v⟩ := a₁.stages.restrict a₁.inc.1.1 dd
  have vm := stable _ dd inc
  rw [a₁.stages.agree v a₁.inc.1.1 (below_top dd) (at_top _ _)] at vm ⊢
  apply tuning_mem a₁ inc v vm _ qw
  rw [a₁.stages.agree v a₁.inc.1.1 (below_top dd) (below_top inc.2.1)]
  exact (v.2 _ (at_top _ _) _).mpr ⟨_,inc.2.1,fun _ h => h⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
