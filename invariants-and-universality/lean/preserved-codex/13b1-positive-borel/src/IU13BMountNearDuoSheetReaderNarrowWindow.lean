import IU13BMountNearDuoSheetReaderRetention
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
variable {π H' γ N Q Q' α' D' : M.obj}

theorem narrower_window (win : Window M Y H β C) (ab : M.mem α β)
    (wa : M.mem M.omega α) (sa : M.mem (M.succ α) Y)
    (rc : RegularCut M Y α I D)
    (hit : ∀ i, M.mem i (M.succ β) → ∀ y, M.atPair I i y ↔ M.atPair H i y) :
    Window M Y H α D := by
  obtain ⟨_,_,_,_,c,_⟩ := win
  refine ⟨wa,sa,(hit _ (below_top ab) _).mp rc.top,I,rc,?_⟩
  intro i hi
  rcases (M.mem_succ _ _).mp hi with ia|rfl
  · exact hit _ (below_top (c.hist.ord.1 _ ab _ ia))
  exact hit _ (below_top ab)

theorem shared_level (a : Throughout M Z Y π σ) (l : Window M Z F β C) (r : Window M Y H β C) :
    SameImages M π σ β C := by
  obtain ⟨_,_,_,_,c,_⟩ := l
  obtain ⟨_,_,_,_,d,_⟩ := r
  exact ⟨a _ c.hist.height d.hist.height,a _ c.inner d.inner,
    fun _ h => a _ (c.hist.trans _ c.inner _ h) (d.hist.trans _ d.inner _ h)⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


