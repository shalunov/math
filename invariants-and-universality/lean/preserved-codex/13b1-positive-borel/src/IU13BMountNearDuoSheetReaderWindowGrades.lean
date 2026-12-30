import IU13BMountNearDuoSheetReaderWithinWindow
import IU13BMountNearDuoSheetReaderGradeSupply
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

theorem grade_in (g : Grade M X M.omega τ α) (s : M.sub P X) :
    Grade M P M.omega τ α :=
  ⟨g.1,g.2.1,g.2.2.1,fun _ a => g.2.2.2 _ (s _ a)⟩

theorem grade_across (l : RegularCut M X β H C) (r : RegularCut M P β H' C)
    (lp : Local M P) (wb : M.mem M.omega β)
    (ab : M.mem α β) (g : Grade M X M.omega τ α) : Grade M P M.omega τ α := by
  refine ⟨g.1,g.2.1,g.2.2.1,?_⟩
  intro f fp m
  apply g.2.2.2 _ (l.hist.trans _ l.inner _ ?_) m
  apply within_window r lp wb (r.ordinals _ wb) (r.ordinals _ ab) fp
  intro p pf
  obtain ⟨i,iw,rfl⟩ := m.1 _ pf
  exact ⟨_,_,iw,(m.2 _ iw).1,rfl⟩

theorem grade_lower (l : RegularCut M X β H C) (r : RegularCut M P β H' C)
    (lx : Local M X) (lp : Local M P) (wt : M.mem M.omega τ)
    (ab : M.mem α β) (g : Grade M X M.omega τ α) :
    ∃ D, M.mem D C ∧ M.mem τ D ∧
      RegularCut M X α H D ∧ RegularCut M P α H' D ∧
      M.mem (M.succ α) X ∧ M.mem (M.succ α) P ∧ AgreeOn M P X τ D := by
  have tb := l.hist.ord.1 _ ab _ g.2.1
  have wb := l.hist.ord.1 _ tb _ wt
  obtain ⟨D,a⟩ := l.hist.exists_at (below_top ab)
  have dc := (l.hist.below (at_top _ _) l.top ab a).1
  have x := g.regular l.hist ab a
  have y := (grade_across l r lp wb ab g).regular r.hist ab (same_level l r ab a)
  exact ⟨D,dc,x.ordinals _ g.2.1,x,y,l.hist.trans _ l.hist.height _ (l.lim _ ab),
    r.hist.trans _ r.hist.height _ (r.lim _ ab),lower_agree l r lx lp wb (l.ordinals _ tb) dc⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


