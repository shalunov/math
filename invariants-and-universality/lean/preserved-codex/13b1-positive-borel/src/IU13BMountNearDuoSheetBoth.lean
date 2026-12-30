import IU13BMountNearDuoSheetProgress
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
def BothTurns (p₀ : Policy e₁ Clock νH) (r₁ : Loom.GStarRound M)
    (h₀ P₀ f₀ z d x ξ w p : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P₀ ∧ M.mem Y P₀ ∧ M.mem j P₀ ∧ M.mem R (M.app F z) ∧
    M.mem w L ∧ M.mem w (M.app j R) ∧ Derived.Bridge M z F Y j d ρ L l t ∧
    Link M (M.app f₀ a₁.codes) d (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) R ∧
    (∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) ∧
    Progress p₀ r₁ h₀ d R ξ w L ρ l t

theorem AlternatingIssuer.both
    (step : ForwardStep e₁ Γ r₁.k r₁.s r₁.t A τ r₁.u d z (provisions e₁ Catalog (extra M νH Table Z))
      α ρ T j f μ V P' f')
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (zd : M.mem z δ)
    (turn : Turn p₀ h₀ r₁) (link : Attached e₁)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (cut : Shorter e₁ r₁.k r₁.u d x)
    (full : AcrossRanks a₁ (M.succ r₁.k) p Witness.query)
    (old : AlternatingIssuer p₀ r₁ P' f' z d x ξ w p) :
    BothTurns p₀ r₁ h₀ P' f' z d x ξ w p := by
  obtain ⟨F,r,L,Y,j₀,l,t,R,lev,zr,rd,lu,yu,ju,rx,wl,wj,br,decl,sec⟩ := old
  have env := step.held
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  have rz := rx
  rw [←a₁.stages.agree lev a₁.inc.1.1 (below_top zd) (at_top _ _)] at rz
  have small := a₁.stages.trans a₁.inc.1.1 (at_top _ _) _ (a₁.stages.mono a₁.inc.1.1 (at_top _ _) zd _ rz)
  have ok := decl.witnessed turn link ud cut full (codes_back env reg step.small) small
  exact ⟨F,r,L,Y,j₀,l,t,R,lev,zr,rd,lu,yu,ju,rx,wl,wj,br,decl,ok,sec.progress turn ok⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
