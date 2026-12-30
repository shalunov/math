import IU13BMountSlotIncluded
import IU13BMountSlotHeight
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


theorem Carries.restore (old : Carries M Tree V νL k h)
    (delay : Current.Delay M D S Γ Tree) (jw : M.mem j M.omega) (vm : M.Map V j Γ)
    (kw : M.mem k M.omega) (ind : Indexed M k h)
    (level : M.mem η (M.succ θ)) (hm : M.Map h M.omega (M.app Tower η))
    (cap : MaxOrdinal M (M.app Tower η) (M.app h (M.succ k)))
    (sm : M.Map s k M.two) (tm : M.Map t k M.omega) (ut : M.mem u e.atoms.types)
    (truth : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats η) h (M.app e.payload u))
    (node : e.atoms.node u s t) :
    η = M.succ νL ∧ ∃ X, M.Map X k Γ ∧ M.sub V X ∧ M.mem (M.ordered (M.ordered s t) X) Tree ∧
      NativeRule6Tuple M Tree X k νL h ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree k X u νL := by
  have blank := delay.start
  have first := old.first.tree kw blank ind cap.1
  obtain ⟨height,last,hit⟩ := old.current kw ind level hm cap sm tm truth node
  obtain ⟨X,xm,xt,slots⟩ := labels_from_node delay sm hm first hit
  have xv := old.included jw vm blank kw first cap.1 hm slots
  have tu := indexed_tuple ind hm kw xm first last slots
  obtain ⟨_,levels⟩ := a₀.lev.1
  exact ⟨height,X,xm,xv,xt,tu,η,_,_,_,_,h,height,(levels.2 _ level).2,
    (a₀.satMap.2 _ level).2,(e.lm.2 _ ut).2,(e.pm.2 _ ut).2,
    hm,slots_iff.mpr tu,truth⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
