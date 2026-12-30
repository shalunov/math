import IU13BMountNearDuoSheetWrap
import IU13BMountNearDuoSheetAnswer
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
variable {f₀ Y l₁ l₂ V' : M.obj}

def Second (p₀ : Policy e₁ Clock νH) (r₁ : Loom.GStarRound M)
    (d R ξ w L ρ l₁ l₂ : M.obj) :=
  ∀ U, ∃ μ V E F H K T B P G f,
    M.Cofinality μ μ ∧ levels M μ V ∧ M.mem θ μ ∧ M.mem U (M.app V μ) ∧
    SourceTables M (M.app W δ) d ρ E F H K l₁ l₂ ∧
    Plane M (M.app V μ) d ρ E F H T B P G ∧ Constants M (M.app V μ) d G M.omega P f ∧
    AtCut e₁ d r₁.u R (M.app V μ) P f ∧ M.sub ρ (M.app f d) ∧ M.sub L (M.app f (M.app W d)) ∧
    M.mem w (M.app f R) ∧ Entered e₁ f ξ (M.succ r₁.k) w ∧ M.mem ξ (M.app f d) ∧
    (shiftedAtoms e₁ f).node w M.empty M.empty ∧ (shiftedAtoms e₁ f).node w r₁.s r₁.t ∧
    Loom.GStarI (shiftedAtoms e₁ f) (shiftAnswer M f r₁ w) ∧
    Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w)

theorem respond
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (turn : Turn p₀ h₀ r₁) (link : Attached e₁) (seven : RuleSeven e₁)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (cut : Shorter e₁ r₁.k r₁.u d x)
    (ans : Returned e₁ f₀ Catalog r₁.k r₁.s r₁.t X d x y ξ w)
    (come : Reenter e₁ r₁ β g d x ξ w)
    (full : AcrossRanks a₁ (M.succ r₁.k) p Witness.query)
    (decl : Link M C d (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) R)
    (codes : M.sub C a₁.codes)
    (br : Derived.Bridge M α V' Y j d ρ L l₁ l₂)
    (ad : M.mem α δ) (rd : M.mem ρ δ)
    (rx : M.mem R (M.app V' α)) (wl : M.mem w L) (hit : M.mem w (M.app j R)) :
    Second p₀ r₁ d R ξ w L ρ l₁ l₂ := by
  have dd := (pair_domain e₁.dm ud).2
  have below := from_reentry come cf dt dd
  intro U
  obtain ⟨o,ord,top,_,keep⟩ := IU13B1.SmallNames.sufficient_height a₁.ord dt (wrap p₀ r₁.u R U)
  obtain ⟨μ,cm,km⟩ := Derived.regular_room ord
  obtain ⟨V,v⟩ := levels.exists_of_ordinal cm.1.1
  obtain ⟨Q,q⟩ := v.restrict cm.1.1 km
  have tm := cm.1.1.1 _ km _ top
  have dm := cm.1.1.1 _ tm _ dt
  have am := cm.1.1.1 _ dm _ ad
  have dm₀ := cm.1.1.1 _ dm _ dd
  have yes := keep Q q
  rw [←v.agree q cm.1.1 (below_top km) (at_top _ _)] at yes
  obtain ⟨E,F,H,K,T,B,P,G,f,table,plane,el,co,fix,jump,region,test⟩ :=
    br.extend a₁.inc a₁.stages ad rd cm v am
  have same := v.agree a₁.stages cm.1.1 (below_top dm) (below_top dd)
  have rk := v.mono cm.1.1 (at_top _ _) dm₀
  rw [same] at rk
  have reg := br.crit
  obtain ⟨uz,ax,mx,cx,step⟩ := unpack p₀ (v.mono cm.1.1 (at_top _ _) km _ yes)
    plane.loc.trans plane.trans el dd reg rk (by
      intro i im
      rw [←same] at im
      exact el.fix_level v cm.1.1 ⟨reg.1,.inr reg.2.1⟩ (below_top dm₀) plane.trans fix im)
  rw [←a₁.stages.agree br.levels a₁.inc.1.1 (below_top ad) (below_top br.small)] at region
  have move := (test _ rx _ wl).mpr hit
  have rx' := rx
  rw [←a₁.stages.agree br.levels a₁.inc.1.1 (below_top ad) (at_top _ _)] at rx'
  have small := a₁.stages.trans a₁.inc.1.1 (at_top _ _) _ (a₁.stages.mono a₁.inc.1.1 (at_top _ _) ad _ rx')
  exact ⟨μ,V,E,F,H,K,T,B,P,G,f,cm,v,tm,uz,table,plane,co,step,jump,region,move,
    step.answer below mx cx ax turn link seven ud cut ans full decl codes small move⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
