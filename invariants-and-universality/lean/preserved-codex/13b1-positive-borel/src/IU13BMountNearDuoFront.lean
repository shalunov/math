import IU13BMountNearDuoToken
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

theorem front (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem (M.succ νH) (M.succ θ))
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (tree : M.mem Tree (M.app Tower νL))
    (vm : M.Map X k Γ) (node : M.mem (M.ordered y X) Tree)
    (gm : M.Map g M.omega (M.app Tower (M.succ νH))) (tu : NativeRule6Tuple M Tree X k νH g) :
    ∃ A, M.mem A (M.app Tower (M.succ νH)) ∧ M.Map A (M.succ k) (M.app Tower (triple M νL)) ∧
      ∀ i, M.mem i (M.succ k) → M.atPair A i (M.app g i) := by
  have lower := below_top (below_le a₀.ord a₀.anchor (at_top _ _))
  have tr := a₀.lev.trans a₀.ord lower
  have sub := tr _ (ordered_parts tr (tr _ tree _ node)).2
  have kept := native_rule6_kept_values kw vm gm tu tree (fun i ik => sub _ (vm.2 i ik).2)
  have ob := ordinal_le a₀.ord bt
  have high := below_le a₀.ord bt (room ob (below_top gap)).1
  have mono := a₀.lev.mono a₀.ord (below_top high) (below_top (below_top (at_top M νL)))
  have qw := M.laws.infinity.1.2 _ kw
  obtain ⟨A,r⟩ := M.relate (M.succ k) (M.app Tower (triple M νL)) (M.env g)
    (fun v => M.atPair (v 2) (v 0) (v 1)) (by sets16410)
  change M.Rel (M.succ k) (M.app Tower (triple M νL)) A (M.atPair g) at r
  have am := (r.map (by
    intro i iq
    exact ⟨_,mono _ (kept i iq),(gm.2 _ (M.omega_ord.1 _ qw _ iq)).2,fun _ _ h => (map_at gm h).symm⟩)).1
  exact ⟨A,graph a₀ bt (below_top gap) (below_top (below_top (below_top a₀.high)))
    (M.omega_ord.1 _ qw) am,am,fun i iq =>
      (r.2 _ _ iq (mono _ (kept i iq))).mpr (gm.2 _ (M.omega_ord.1 _ qw _ iq)).2⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
