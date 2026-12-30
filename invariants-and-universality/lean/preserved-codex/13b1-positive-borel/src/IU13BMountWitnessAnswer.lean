import IU13BMountWitnessOldLink
import IU13BMountWitnessDispatch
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

open IU13B2.Dyadic.InternalTree
def offered (N : ZFCModel.{0}) (U F S u : N.obj) :=
  N.ordered U (N.ordered F (N.ordered S u))

theorem offered_parts {N : ZFCModel.{0}} {U F S u Z : N.obj}
    (tr : N.isTrans Z) (entry : N.mem (offered N U F S u) Z) :
    N.mem U Z ∧ N.mem F Z ∧ N.mem S Z ∧ N.mem u Z := by
  obtain ⟨x,y⟩ := ordered_parts tr entry
  obtain ⟨b,c⟩ := ordered_parts tr y
  exact ⟨x,b,ordered_parts tr c⟩

theorem answer
    (stage : Staged e₁ (offered M U A e₁.atoms.subtype r₁.u) α ρ d T j f μ V P' f' τ w r₁)
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (link : Attached e₁) (kw : M.mem r₁.k M.omega)
    (ut : M.mem r₁.u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain r₁.u d)
    (ua : M.atPair e₁.atoms.arity r₁.u (M.succ (M.succ r₁.k)))
    (full : AcrossRanks a₁ (M.succ r₁.k) p query)
    (rm : M.mem R (M.app V μ)) (hit : M.mem w (M.app f' R))
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) :
    IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms e₁ f') (shiftAnswer M f' r₁ w) := by
  have tr := stage.held.lev.trans stage.held.cf.1.1 (at_top _ _)
  obtain ⟨_,_,sx,ux⟩ := offered_parts tr stage.keeps
  exact stage.answer.mpr (dispatch stage.held.arrow tr stage.held.trans rm sx ux
    (fun v hv => linked cmp link kw ut ud ua full (ok v hv)) hit)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
