import IU13BMountWitnessForces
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

variable {νH X v Γ ρ : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}

theorem old (cmp : OddComparison e₁ νH k X s t u d x τ w g h)
    (kw : M.mem k M.omega) (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k)))
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (pad : NativePaddedDcpPrefix M (M.app Tower νH) M.omega M.empty (M.succ k) g a)
    (across : AcrossRanks a₁ (M.succ k) p query)
    (screen : Screen e₁ query νH (M.succ k) (key a₁ (M.succ k)) a R)
    (vr : M.mem v R)
    (low : M.mem (M.ordered (key a₁ (M.succ k)) v) (M.app W d)) :
    M.mem (fitted a₁ p (key a₁ (M.succ k)) v) (M.app e₁.payload u) ∧
    Repeats M M.omega Tower a₁.sats e₁.lang e₁.payload δ θ e₁.atoms.arity v u := by
  obtain ⟨vt,packed⟩ := screen v vr
  have dd := a₁.inc.1.1.1 _ cmp.small _ cmp.jump
  have kd := a₁.stages.mono a₁.inc.1.1 (at_top _ _) dd _ low
  have rc := sound a₁ (below_top (below_le a₁.ord bt (at_top _ _))) db kw packed
  have up : RecordAt a₁ k v (M.succ νH) g := by
    refine rc.raise ?_
    intro i iq
    obtain ⟨z,tg,ta⟩ := pad.2.1 i iq
    exact (map_at cmp.upperMap tg).trans (map_at pad.1 ta).symm
  have trueAt := (across.2 _ bt (below_top db) _ kd _ cmp.upperMap).mpr (up.pack bt (below_top db) kw)
  have lang : LanguageRow a₁ (M.succ k) d (M.app e₁.lang x) :=
    e₁.langs _ _ _ cmp.shortMem cmp.shortDom cmp.shortArity
  have mem := ((cmp.cut _).mp ((cmp.shortTruth _).mpr ⟨across.1.packet dd low lang,trueAt⟩)).1
  exact ⟨mem,forces e₁ kw vt ua mem kd across⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
