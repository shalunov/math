import IU13BMountNearDecoded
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

variable (env : Envelope a₁ α ρ τ T j f U μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f)
include env reg

theorem delta (ad : M.mem α δ) :
    M.app f' δ = δ ∧ M.sub (M.app f' (M.app W δ)) (M.app W δ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,same,_,_,src⟩ := env.tables
  have dx := env.includes _ (reg.inside a₁ (reg.lev.ordinals reg.inc.1.1 (at_top _ _)))
  have rank := env.includes _ reg.rank
  have into := (env.lev.trans env.cf.1.1 (at_top _ _)) _ rank
  exact ⟨src.fixes_delta reg.inc reg.lev ad same into rank dx,
    src.below_delta reg.inc reg.lev ad same into rank⟩

theorem codes_back (ad : M.mem α δ) : M.sub (M.app f' a₁.codes) a₁.codes := by
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  obtain ⟨W',lev⟩ := reg.lev.restrict reg.inc.1.1 td
  have eq := reg.lev.agree lev reg.inc.1.1 (below_top td) (at_top _ _)
  have om := Rule5.rank_omega_mem reg.strong lev
  have pw := Rule5.rank_power_mem reg.strong lev om
  have rw₀ := parse_raw_rank reg.strong lev a₁.sy
  have en := Rule5.rank_map_mem reg.strong lev om om a₁.addr.enc
  rw [←eq] at pw rw₀ en om
  have low x (h : M.mem x (M.app W τ)) :=
    env.includes _ (reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) td _ h))
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  have cx := env.includes _ (reg.inside a₁ a₁.codes_low)
  have dec := lift_decoded env.arrow tr env.trans (low _ om) (low _ pw)
    (low _ rw₀) (low _ en) (env.includes _ reg.rank) cx (decoder a₁)
  rw [env.fixed reg om,env.fixed reg pw,env.fixed reg rw₀,env.fixed reg en] at dec
  exact dec.subset a₁ (delta env reg ad).2

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
