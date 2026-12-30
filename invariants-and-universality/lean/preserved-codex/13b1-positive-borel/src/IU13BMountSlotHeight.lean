import IU13BMountSlotCover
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


theorem Carries.current (old : Carries M Tree V νL k h)
    (kw : M.mem k M.omega) (ind : Indexed M k h)
    (level : M.mem η (M.succ θ)) (hm : M.Map h M.omega (M.app Tower η))
    (cap : MaxOrdinal M (M.app Tower η) (M.app h (M.succ k)))
    (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (truth : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats η) h (M.app e.payload u))
    (node : e.atoms.node u s t) :
    η = M.succ νL ∧ M.app h (M.succ k) = νL ∧ Current.NodeAt M k s t h := by
  let β := M.app h (M.succ k)
  have value : M.Ordinal νL := ord_mem a₀.ord (below_le a₀.ord a₀.anchor (at_top _ _))
  have nu : M.mem νL (M.app Tower η) := by
    obtain ⟨i,im,ei⟩ := old.last
    have bound := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
    exact ei ▸ (hm.2 _ (M.omega_ord.1 _ bound _ im)).1
  have db : M.mem δ β := by
    rcases cap.2.2 _ nu value with he|lt
    · exact (congrArg (M.mem δ) he).mp a₀.high
    exact cap.1.1 _ lt _ a₀.high
  have eq : η = M.succ β := actual_height a₀.ord a₀.lev level cap
  subst η
  have test := ((e.current kw sm tm level db hm truth).mp node).2
  have ev := old.last.height kw ind value hm test
  exact ⟨congrArg M.succ ev,ev,test⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
