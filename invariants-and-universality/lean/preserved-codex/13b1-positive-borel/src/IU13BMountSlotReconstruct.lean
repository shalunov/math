import IU13BMountSlotWellPlaced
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


theorem Placed.reconstruct (placed : Placed e u) (delay : Current.Delay M D S Γ Tree)
    (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (jw : M.mem j M.omega) (vm : M.Map V j Γ) (kw : M.mem k M.omega)
    (old : Carries M Tree V νL k h)
    (ht : M.mem η (M.succ θ)) (hm : M.Map h M.omega (M.app Tower η))
    (truth : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats η) h (M.app e.payload u))
    (sm : M.Map s k M.two) (tm : M.Map t k M.omega) (node : e.atoms.node u s t) :
    η = M.succ νL ∧ ∃ X, M.Map X k Γ ∧ M.sub V X ∧ M.mem (M.ordered (M.ordered s t) X) Tree ∧
      NativeRule6Tuple M Tree X k νL h ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree k X u νL := by
  have vo := ord_mem a₀.ord (below_le a₀.ord a₀.anchor (at_top _ _))
  obtain ⟨i,hi,eq⟩ := old.last
  have bound := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  have val : M.mem νL (M.app Tower η) := eq ▸ (hm.2 _ (M.omega_ord.1 _ bound _ hi)).1
  have lt := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev ht vo val
  obtain ⟨ind,top⟩ := placed.reread ut ar kw ht ((ordinal_le a₀.ord ht).1 _ lt _ a₀.high) hm truth
  exact old.restore delay jw vm kw ind ht hm top sm tm ut truth node

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
