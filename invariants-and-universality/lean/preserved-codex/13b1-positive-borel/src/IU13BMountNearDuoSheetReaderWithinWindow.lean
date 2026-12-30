import IU13BMountNearDuoSheetReaderInteriorPair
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
variable {H' : M.obj}
theorem same_level (l : RegularCut M X β H C) (r : RegularCut M P β H' C)
    (ab : M.mem α β) (a : M.atPair H α D) : M.atPair H' α D := by
  obtain ⟨D',a'⟩ := r.hist.exists_at (below_top ab)
  have sub := (l.hist.lower ab).common (r.hist.lower ab) a a'
  have sup := (r.hist.lower ab).common (l.hist.lower ab) a' a
  have x := l.hist.trans _ l.inner
  have p := r.hist.trans _ r.inner
  have eq := M.laws.ext D D' fun y =>
    ⟨fun h => sub _ h (p _ ((l.hist.below (at_top _ _) l.top ab a).2 _ h)),
     fun h => sup _ h (x _ ((r.hist.below (at_top _ _) r.top ab a').2 _ h))⟩
  rwa [eq]

theorem within_window (c : RegularCut M X β H C)
    (lx : Local M X) (wb : M.mem M.omega β)
    (tc : M.mem τ C) (dc : M.mem D C) (fx : M.mem f X)
    (shape : ∀ p, M.mem p f → ∃ i y, M.mem i τ ∧ M.mem y D ∧ p = M.ordered i y) :
    M.mem f C := by
  obtain ⟨i,ib,A,edge,ta,da⟩ := c.common_level tc dc
  have ax := (c.hist.below (at_top _ _) c.top ib edge).1
  have tr := c.hist.transitive (below_top ib) edge
  obtain ⟨sq,sc,s⟩ := (c.relative_local lx wb).square ax
  apply c.downward fx sc
  intro p pf
  obtain ⟨i,y,it,yd,eq⟩ := shape p pf
  exact (s _).mpr ⟨_,_,tr _ ta _ it,tr _ da _ yd,eq⟩

theorem lower_agree (l : RegularCut M X β H C) (r : RegularCut M P β H' C)
    (lx : Local M X) (lp : Local M P) (wb : M.mem M.omega β)
    (tc : M.mem τ C) (dc : M.mem D C) :
    AgreeOn M P X τ D := by
  intro f shape
  exact ⟨fun p => l.hist.trans _ l.inner _ (within_window r lp wb tc dc p shape),
    fun x => r.hist.trans _ r.inner _ (within_window l lx wb tc dc x shape)⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


