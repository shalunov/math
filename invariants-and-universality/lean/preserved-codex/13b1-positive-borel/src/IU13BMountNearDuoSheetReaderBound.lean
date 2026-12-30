import IU13BMountNearDuoSheetReaderExceeds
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
theorem language_low (a₀ : Materials M δ W θ Tower νL Pool Par)
    (inc : Inaccessible M d) (dd : M.mem d δ) (td : M.mem τ d)
    (lang : LanguageRow a₀ q τ C) (sub : M.sub B C) :
    M.mem B (M.app W d) := by
  obtain ⟨L,lev⟩ := a₀.stages.restrict a₀.inc.1.1 dd
  rw [a₀.stages.agree lev a₀.inc.1.1 (below_top dd) (at_top _ _)]
  have sd := Rule5.inaccessible_no_last_rank inc _ td
  have sv : M.mem (M.app W (M.succ τ)) (M.app L d) := by
    rw [←a₀.stages.agree lev a₀.inc.1.1 (below_top dd) (at_top _ _)]
    exact (a₀.stages.2 _ (below_top dd) _).mpr ⟨_,sd,fun _ h => h⟩
  have st := below_top (a₀.inc.1.1.1 _ dd _ sd)
  obtain ⟨D,pr⟩ := M.cartesian M.omega (M.app W (M.succ τ))
  obtain ⟨F,pr'⟩ := M.cartesian a₀.rawStock (M.power D)
  have small := Rule5.limit_rank_product_object inc lev (Rule5.rank_omega_mem inc lev) sv pr
  apply Rule5.rank_subset_mem lev (Rule5.limit_rank_product_object inc lev
    (parse_raw_rank inc lev a₀.sy) (Rule5.rank_power_mem inc lev small) pr')
  intro z zb
  obtain ⟨⟨zc,c,name,rfl,range'⟩,_⟩ := (lang _).mp (sub _ zb)
  obtain ⟨c',n',cr,nm,pair⟩ := (a₀.prod _).mp zc
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) pair
  obtain ⟨A,aw,am⟩ := a₀.finite.bound a₀.addr.enc _ nm
  refine (pr' _).mpr ⟨_,_,cr,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro v vn
  obtain ⟨i,ia,rfl⟩ := am.1 _ vn
  refine (pr _).mpr ⟨_,_,aw _ ia,?_,rfl⟩
  rcases range' i _ vn with hr | rfl
  · exact a₀.stages.mono a₀.inc.1.1 st (at_top _ _) _ hr
  exact a₀.stages.ordinals a₀.inc.1.1 st _ (at_top _ _)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
