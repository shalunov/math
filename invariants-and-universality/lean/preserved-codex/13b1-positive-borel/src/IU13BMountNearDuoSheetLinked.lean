import IU13BMountNearDuoSheetOccurs
import IU13BMountNearDuoSheetRestored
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
set_option maxHeartbeats 2200000
theorem Rows.linked (cmp : Rows e₁ νH k X d x τ w g h)
    (names : ExactNames e₁)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (wr : M.mem w (M.app W ρ)) (ta : M.mem τ ρ)
    (trans : Transport a₁ νH g (M.succ k) d i α E P T c j a C₀ y C B (M.app e₁.payload x) J)
    (raised : Raised a₁ α ρ d T j f)
    (read : ReadsUntil a₁ νH (M.succ k) ρ a C₀ y (M.app e₁.payload x) J f)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (full : AcrossRanks a₁ (M.succ k) p Witness.query) :
    ∃ R, M.sub R (M.app W d) ∧ M.mem w (M.app f R) ∧
      Link M a₁.codes d (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
        (key a₁ (M.succ k)) (M.app e₁.payload x) R := by
  obtain ⟨_,reg⟩ := raised.region cf dt ad
  have dd := a₁.inc.1.1.1 _ reg.small _ reg.past
  have sw := M.laws.infinity.1.2 _ kw
  have kd := fixed_key stable dd reg.strong sw
  obtain ⟨R,sub,hit,low⟩ := cmp.occurs stable cf dt ad bt db gap wr ta trans raised read kw vm full
  refine ⟨R,sub,hit,?_⟩
  intro v vr
  have b := below_top (below_le a₁.ord bt (at_top _ _))
  have vd := sub _ vr
  obtain ⟨vt,prior⟩ := low _ vr
  obtain ⟨dom,ar⟩ := narrow e₁ kw b dd vd vt prior
  obtain ⟨Y,lev⟩ := a₁.stages.restrict a₁.inc.1.1 dd
  have leq := a₁.stages.agree lev a₁.inc.1.1 (below_top dd) (at_top _ _)
  rw [leq] at kd vd
  have pair := Rule5.rank_limit_closed_ordered lev reg.strong.1.1
    (Rule5.inaccessible_no_last_rank reg.strong) kd vd
  rw [←leq] at pair
  have up : Witness.RecordAt a₁ k v (M.succ νH) g := by
    refine prior.raise ?_
    intro n nq
    obtain ⟨z,tg,ta⟩ := trans.lower.padded.2.1 n nq
    exact (map_at cmp.upperMap tg).trans (map_at trans.lower.padded.1 ta).symm
  have trueAt := (full.2 _ bt (below_top db) _
    (a₁.stages.mono a₁.inc.1.1 (at_top _ _) dd _ pair) _ cmp.upperMap).mpr (up.pack bt (below_top db) kw)
  have lang : LanguageRow a₁ (M.succ k) d (M.app e₁.lang x) :=
    e₁.langs _ _ _ cmp.shortMem cmp.shortDom cmp.shortArity
  exact ⟨M.app e₁.atoms.domain v,dom,M.app e₁.payload v,(M.laws.power_spec _ _).mp (e₁.pm.2 _ vt).1,
    names v (M.app e₁.atoms.domain v) (M.succ k) vt (e₁.dm.2 _ vt).2 ar,(cmp.shortTruth (fitted a₁ p (key a₁ (M.succ k)) v)).mpr ⟨full.1.packet dd pair lang,trueAt⟩⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
