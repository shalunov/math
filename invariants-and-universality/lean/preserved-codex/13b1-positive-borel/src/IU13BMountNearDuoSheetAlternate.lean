import IU13BMountNearDuoSheetObtain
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
def AlternatingIssuer (p₀ : Policy e₁ Clock νH) (r₁ : Loom.GStarRound M)
    (P₀ f₀ z d x ξ w p : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P₀ ∧ M.mem Y P₀ ∧ M.mem j P₀ ∧ M.mem R (M.app F z) ∧
    M.mem w L ∧ M.mem w (M.app j R) ∧ Derived.Bridge M z F Y j d ρ L l t ∧
    Link M (M.app f₀ a₁.codes) d (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) R ∧
    Second p₀ r₁ d R ξ w L ρ l t

theorem alternating_issuer
    (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem r₁.k M.omega) (full : AcrossRanks a₁ (M.succ r₁.k) p Witness.query)
    (tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (step : ForwardStep e₁ Γ r₁.k r₁.s r₁.t A τ r₁.u d z (provisions e₁ Catalog (extra M νH Table Z))
      α ρ T j f μ V P' f')
    (cut : Inaccessible M z) (dz : M.mem d z) (zd : M.mem z δ)
    (xe : Entered e₁ f' d r₁.k x)
    (vm : M.Map X r₁.k (M.app f' Γ)) (hit : M.mem (M.ordered (M.ordered r₁.s r₁.t) X) (M.app f' Tree))
    (hi : LowerRecord M M.empty M.omega (M.app f' Tower) (M.app f' a₁.sats) (M.app f' e₁.lang)
      (M.app f' e₁.payload) (M.app f' Table) (M.app f' Tree) r₁.k X (M.app f' νH)
      (M.succ (M.app f' νH)) x d (M.app e₁.payload x) (M.succ r₁.k))
    (ans : Returned e₁ f' Catalog r₁.k r₁.s r₁.t X d x y ξ w)
    (turn : Turn p₀ h₀ r₁) (link : Attached e₁) (seven : RuleSeven e₁)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (short : Shorter e₁ r₁.k r₁.u d x)
    (come : Reenter e₁ r₁ β g d x ξ w) :
    AlternatingIssuer p₀ r₁ P' f' z d x ξ w p := by
  obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 zd
  obtain ⟨a,ad,L,lu,Y,yu,j₁,ju,l,_,t,_,R,rx,J,_,za,wl,diag,jr,wj,decl⟩ :=
    obtain_issue names wood stable cf dt bt db gap kw full tbl step cut lev dz zd xe vm hit hi ans
  have env := step.held
  have xu := (true_ranks env step.high cut lev dz).2.1
  have br := decode (Cut.target_stock env dt) cut lev dz xu yu lu diag
  rw [←map_at br.elem.1 jr] at wj
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  exact ⟨F,a,L,Y,j₁,l,t,R,lev,za,ad,lu,yu,ju,rx,wl,wj,br,decl,
    respond cf dt turn link seven ud short ans come full decl (codes_back env reg step.small)
      br zd ad rx wl wj⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
