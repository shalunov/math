import IU13BMountNearDuoSheetReaderShelters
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
theorem ground_shelter (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    Sheltered M (M.app V μ) δ := by
  have tr := v.trans o (at_top _ _)
  have sub := v.mono o (at_top _ _) dm
  rw [v.agree lev o (below_top dm) (at_top _ _)] at sub
  intro β bd ina C _ wide
  have cut := actual_inaccessible inc lev tr sub bd ina
  obtain ⟨F,st⟩ := lev.restrict inc.1.1 bd
  have bm := o.1 _ dm _ bd
  have eq := ((wide_iff o v (at_top _ _)).mp wide).2.trans (v.agree st o (below_top bm) (at_top _ _))
  subst C
  refine ⟨st.trans cut.1.1 (at_top _ _),st.ordinals cut.1.1 (at_top _ _),squares cut st,
    fun _ h _ _ small => Rule5.rank_subset_mem st h small,?_⟩
  exact fun D dd => ⟨M.power D,Rule5.rank_power_mem cut st dd,fun x _ => M.laws.power_spec D x⟩

theorem image_shelter (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ)
    (arrow : Elementary M (M.app V μ) P f) (tp : M.isTrans P) (fix : M.app f δ = δ) :
    Sheltered M P δ := by
  have dx := v.ordinals o (at_top _ _) _ dm
  have h := (transport_local (sheltered_code 0) arrow (v.trans o (at_top _ _)) tp 0
    (fun _ => δ) dx (fun _ _ => dx)).mp (ground_shelter inc lev o v dm)
  rwa [fix] at h
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
