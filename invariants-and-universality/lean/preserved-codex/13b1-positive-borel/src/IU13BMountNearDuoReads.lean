import IU13BMountNearDuoDemand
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

variable {c₀ : M.obj}
theorem reads (pr : ProgramAt a₀ q c₀ Require)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (dd : M.mem d δ)
    (kd : M.mem (operand a₀ q) (M.app W δ)) (gm : M.Map g M.omega (M.app Tower (M.succ β))) :
    M.atPair (M.app a₀.sats (M.succ β)) (Symbol a₀ c₀ (operand a₀ q) d) g ↔
    Checks M (M.app Tower (M.succ β)) δ (operand a₀ q) d q g Require :=
  pr.2 _ bt (below_top db) _ _ kd (a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ dd) _ gm

theorem accepts (pr : ProgramAt a₀ q c₀ Require)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (dd : M.mem d δ) (kd : M.mem (operand a₀ q) (M.app W δ)) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β))) (moves : MovesAt a₀ β d q g) :
    M.atPair (M.app a₀.sats (M.succ β)) (Symbol a₀ c₀ (operand a₀ q) d) g := by
  apply (reads pr bt db dd kd gm).mpr
  intro a _ front
  obtain ⟨t,tu,kept,body⟩ := moves
  exact (require_iff a₀).mpr ⟨t,tu,body,fun i iq =>
    ⟨_,(gm.2 _ (M.omega_ord.1 _ qw _ iq)).1,front i iq,kept i iq⟩⟩

theorem applies (pr : ProgramAt a₀ q c₀ Require)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (dd : M.mem d δ) (kd : M.mem (operand a₀ q) (M.app W δ))
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (hit : M.atPair (M.app a₀.sats (M.succ β)) (Symbol a₀ c₀ (operand a₀ q) d) g)
    (au : M.mem a (M.app Tower (M.succ β))) (am : M.Map a q U)
    (front : ∀ i, M.mem i q → M.atPair a i (M.app g i)) :
    MovesAt a₀ β d q g := by
  obtain ⟨t,tu,body,kept⟩ := (require_iff a₀).mp ((reads pr bt db dd kd gm).mp hit _ au front)
  refine ⟨t,tu,?_,body⟩
  intro i iq
  obtain ⟨x,_,ix,read⟩ := kept _ iq
  rw [←map_at am (front i iq),map_at am ix]
  exact read

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
