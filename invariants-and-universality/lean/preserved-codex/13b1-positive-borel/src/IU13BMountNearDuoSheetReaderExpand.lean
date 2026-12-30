import IU13BMountNearDuoSheetReaderRetain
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
def Expanded (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A τ w R u L ρ l t : M.obj)
    (U μ V P f : M.obj) :=
  ∃ E F H K T B G,
    M.Cofinality μ μ ∧ levels M μ V ∧ M.mem θ μ ∧ M.mem U (M.app V μ) ∧
    SourceTables M (M.app W δ) τ ρ E F H K l t ∧
    Plane M (M.app V μ) τ ρ E F H T B P G ∧ Constants M (M.app V μ) τ G M.omega P f ∧
    Along e₁ τ w R (M.app V μ) P f L ∧ Supplies p₀ I₀ E₀ (M.app V μ) ∧
    M.mem Γ (M.app V μ) ∧ M.mem A (M.app V μ) ∧ M.sub ρ (M.app f τ) ∧ M.mem u (M.app f R)

def contain (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A w R U : M.obj) :=
  wrap p₀ w R (tools p₀ I₀ E₀
    (M.ordered Γ (M.ordered A (M.ordered a₁.names (M.ordered a₁.codes (M.ordered (M.app W δ) U))))))

theorem expand (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A w : M.obj)
    (dt : M.mem δ θ) (br : Derived.Bridge M z F Y j τ ρ L l t)
    (zd : M.mem z δ) (rd : M.mem ρ δ)
    (rx : M.mem R (M.app F z)) (ul : M.mem u L) (hit : M.mem u (M.app j R))
    (U : M.obj) : ∃ μ V P f, Expanded p₀ I₀ E₀ Γ A τ w R u L ρ l t U μ V P f := by
  have td := a₁.inc.1.1.1 _ zd _ br.small
  obtain ⟨o,ord,top,_,keep⟩ := IU13B1.SmallNames.sufficient_height a₁.ord dt (contain p₀ I₀ E₀ Γ A w R U)
  obtain ⟨μ,cm,km⟩ := Derived.regular_room ord
  obtain ⟨V,v⟩ := levels.exists_of_ordinal cm.1.1
  obtain ⟨Q,q⟩ := v.restrict cm.1.1 km
  have tm := cm.1.1.1 _ km _ top
  have dm := cm.1.1.1 _ tm _ dt
  have am := cm.1.1.1 _ dm _ zd
  have tm₀ := cm.1.1.1 _ dm _ td
  have yes := keep Q q
  rw [←v.agree q cm.1.1 (below_top km) (at_top _ _)] at yes
  obtain ⟨E,F',H,K,T,B,P,G,f,table,plane,el,co,fix,jump,region,test⟩ :=
    br.extend a₁.inc a₁.stages zd rd cm v am
  have same := v.agree a₁.stages cm.1.1 (below_top dm) (below_top td)
  have rk := v.mono cm.1.1 (at_top _ _) tm₀
  rw [same] at rk
  have reg := br.crit
  have tx := plane.loc.trans
  obtain ⟨tool,_,_,_,step⟩ := unpack p₀ (v.mono cm.1.1 (at_top _ _) km _ yes)
    tx plane.trans el td reg rk (by
      intro i im
      rw [←same] at im
      exact el.fix_level v cm.1.1 ⟨reg.1,.inr reg.2.1⟩ (below_top tm₀) plane.trans fix im)
  rw [←a₁.stages.agree br.levels a₁.inc.1.1 (below_top zd) (below_top br.small)] at region
  obtain ⟨stock,m₁⟩ := supplies cm v dt tm tool
  obtain ⟨gx,m₂⟩ := ordered_parts tx m₁
  obtain ⟨ax,m₃⟩ := ordered_parts tx m₂
  obtain ⟨nx,m₄⟩ := ordered_parts tx m₃
  obtain ⟨cx,m₅⟩ := ordered_parts tx m₄
  obtain ⟨wx,ux⟩ := ordered_parts tx m₅
  exact ⟨μ,V,P,f,E,F',H,K,T,B,G,cm,v,tm,ux,table,plane,co,
    ⟨step,br.closure,region,stock.dx,wx,nx,cx⟩,stock,gx,ax,jump,(test _ rx _ ul).mpr hit⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
