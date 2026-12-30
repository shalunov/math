import IU13BMountWitnessNarrow
import IU13BMountWitnessCompiled
import IU13BMountWitnessLower
import IU13BMountWitnessSelect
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

def WitnessedReply (e : Equipped a₀ Tree Subtype High Cap) (u d x k p v : M.obj) :=
  M.mem v e.atoms.types ∧ M.mem (M.app e.atoms.domain v) d ∧
  M.atPair e.atoms.arity v (M.succ (M.succ k)) ∧
  M.mem (fitted a₀ p (key a₀ (M.succ k)) v) (M.app e.payload x) ∧
  Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity v u

theorem screened (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (wr : M.mem w (M.app W ρ)) (ta : M.mem τ ρ)
    (trans : Transport a₁ νH g (M.succ r₁.k) d i α E P T c j a C₀ y C B (M.app e₁.payload x) J)
    (read : ReadsUntil a₁ νH (M.succ r₁.k) ρ a C₀ y (M.app e₁.payload x) J f')
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (kw : M.mem r₁.k M.omega) (vm : M.Map X r₁.k Γ)
    (ua : M.atPair e₁.atoms.arity r₁.u (M.succ (M.succ r₁.k)))
    (full : AcrossRanks a₁ (M.succ r₁.k) p query) :
    ∃ R, M.mem R (M.app V μ) ∧ M.mem w (M.app f' R) ∧
      ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v := by
  obtain ⟨_,reg⟩ := stage.held.original.region cf dt ad
  have dd := a₁.inc.1.1.1 _ reg.small _ reg.past
  have kd := fixed_key stable dd reg.strong (M.laws.infinity.1.2 _ kw)
  obtain ⟨R,rm,_,scr,small,iffR⟩ := stage.screen cf dt ad bt db wr trans read full kd
  have b := below_top (below_le a₁.ord bt (at_top _ _))
  have rc := chosen cmp kw vm bt gap reg.small reg.reg ta trans.lower.padded
  refine ⟨R,rm,iffR.mpr (rc.pack b db kw),?_⟩
  intro v vr
  obtain ⟨vt,test⟩ := scr _ vr
  have vd := small _ vr
  have prior := sound a₁ b db kw test
  obtain ⟨dom,ar⟩ := narrow e₁ kw b dd vd vt prior
  obtain ⟨Y,lev⟩ := a₁.stages.restrict a₁.inc.1.1 dd
  have low := a₁.stages.agree lev a₁.inc.1.1 (below_top dd) (at_top _ _)
  rw [low] at kd vd
  have pair := Rule5.rank_limit_closed_ordered lev reg.strong.1.1
    (Rule5.inaccessible_no_last_rank reg.strong) kd vd
  rw [←low] at pair
  obtain ⟨hit,rep⟩ := old cmp kw ua bt db trans.lower.padded full scr vr pair
  have code := full.1.packet dd pair
    (show LanguageRow a₁ (M.succ r₁.k) d (M.app e₁.lang x) from
      e₁.langs _ _ _ cmp.shortMem cmp.shortDom cmp.shortArity)
  exact ⟨vt,dom,ar,(cmp.cut _).mpr ⟨hit,((e₁.langs _ _ _ cmp.shortMem cmp.shortDom
    cmp.shortArity _).mp code).2⟩,rep⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
