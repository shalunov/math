import IU13BMountNearForward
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

def Reached (M : ZFCModel.{0}) (Z Ω R Sat L Pay Tree Γ ν k s t V u : M.obj) :=
  ∃ X, M.Map X k Γ ∧ M.sub V X ∧ M.mem (M.ordered (M.ordered s t) X) Tree ∧
    Realized M Z Ω R Sat L Pay Tree k X u ν

theorem backward
    (delay : Current.Delay M D S Γ Tree)
    (jw : M.mem j M.omega) (vm : M.Map V j Γ)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M Tree V j νL g)
    (ht : M.mem (M.succ (M.succ νL)) (M.succ θ))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (wt : M.mem w e.atoms.types) (node : e.atoms.node w s t)
    (response : CoversFront M (M.app Tower (M.succ (M.succ νL))) δ
      (M.ordered (key a₀ k) w) (M.succ (M.succ j)) g query) :
    Reached M M.empty M.omega Tower a₀.sats e.lang e.payload Tree Γ νL k s t V w := by
  obtain ⟨_,h,hm,kept,ind,last,truth⟩ := read e ht a₀.high kw wt response
  have carried := carry jw vm gm tu (fun _ _ => rfl) kept
  have b := below_top (below_le a₀.ord ht (at_top _ _))
  obtain ⟨_,X,xm,sub,hit,_,ok⟩ := carried.restore delay jw vm kw ind b hm
    (show MaxOrdinal M (M.app Tower (M.succ νL)) (M.app h (M.succ k)) by rw [last]; exact last_level a₀.ord a₀.lev b)
    sm tm wt truth node
  exact ⟨X,xm,sub,hit,ok⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
