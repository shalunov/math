import IU13BMountNearDuoSheetReaderTightGraph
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
theorem realize_test (ht : M.mem (triple M β) (M.succ θ)) (qw : M.mem q M.omega)
    (qb : M.mem q β) (gm : M.Map g M.omega (M.app Tower (triple M β)))
    (kept : ∀ i, M.mem i q → M.mem (M.app g i) (M.app Tower β))
    (move : MovesAt a₁ (M.succ (M.succ β)) τ (M.succ q) g) :
    LastFront M (M.app Tower (triple M β)) δ τ (tuning a₁ q) q g run_test := by
  obtain ⟨A,au,am,sub⟩ := tight_graph a₁.lev a₁.ord ht qw qb gm kept
  obtain ⟨t,tu,ret,bound⟩ := move
  refine ⟨A,au,?_,run_test_iff.mpr ⟨t,tu,?_,ret q (at_top _ _),bound⟩⟩
  · intro i iq
    rw [map_at gm (sub _ (am.2 _ iq).2)]
    exact (am.2 _ iq).2
  intro i iq x _ ix
  rw [←map_at gm (sub _ ix)]
  exact ret _ (below_top iq)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
