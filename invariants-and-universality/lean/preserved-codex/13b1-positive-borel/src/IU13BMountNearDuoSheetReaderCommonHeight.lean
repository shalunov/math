import IU13BMountNearDuoSheetReaderAlongHeight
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
theorem common_height (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ A w : M.obj)
    (dt : M.mem δ θ) (br : Derived.Bridge M z F Y j τ ρ L l t)
    (zd : M.mem z δ) (rd : M.mem ρ δ)
    (rx : M.mem R (M.app F z)) (ul : M.mem u L) (hit : M.mem u (M.app j R))
    (shares : ∀ H C, Records M z F τ H C → Overlap M X δ H C j L ρ d)
    (U : M.obj) :
    ∃ μ V P f, Expanded p₀ I₀ E₀ Γ A τ w R u L ρ l t U μ V P f ∧
      Reads M z F j L f ∧ Common M δ d X P := by
  obtain ⟨o,ord,top,_,keep⟩ := IU13B1.SmallNames.sufficient_height a₁.ord dt (contain p₀ I₀ E₀ Γ A w R U)
  obtain ⟨μ,cm,km⟩ := Derived.regular_room ord
  obtain ⟨V,v⟩ := levels.exists_of_ordinal cm.1.1
  obtain ⟨Q,q⟩ := v.restrict cm.1.1 km
  have tm := cm.1.1.1 _ km _ top
  have zm := cm.1.1.1 _ (cm.1.1.1 _ tm _ dt) _ zd
  have yes := keep Q q
  rw [←v.agree q cm.1.1 (below_top km) (at_top _ _)] at yes
  obtain ⟨P,f,ext,test⟩ := along_height p₀ I₀ E₀ Γ A w dt br zd rd rx ul hit cm v tm
    (v.mono cm.1.1 (at_top _ _) km _ yes)
  refine ⟨μ,V,P,f,ext,test,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,path,_,_,_,jump,_⟩ := ext
  obtain ⟨H,C,reg⟩ := records br.cut br.levels br.small
  exact on_both path br cm v rd zm jump test reg (shares H C reg)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
