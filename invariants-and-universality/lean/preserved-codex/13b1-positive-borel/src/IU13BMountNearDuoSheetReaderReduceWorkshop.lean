import IU13BMountNearDuoSheetReaderNarrowWindow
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

theorem lower_shared (hist : History M P b H) (gb : M.mem γ b)
    (top : M.atPair H γ D) (same : Throughout M Z D π σ)
    (l : Window M Z F α C) (r : Window M Y H α C) (ag : M.mem α γ) :
    SameImages M π σ α C := by
  obtain ⟨_,_,_,_,cut,_⟩ := l
  have low := (hist.below (below_top gb) top ag r.2.2.1)
  exact ⟨same _ cut.hist.height (history_contains (hist.lower gb) top _ ag),same _ cut.inner low.1,
    fun _ h => same _ (cut.hist.trans _ cut.inner _ h) (low.2 _ h)⟩

theorem Workshop.reduce (w : Workshop M Z Y F H τ ρ δ β C L)
    (lz : Local M Z) (ly : Local M Y) (od : M.Ordinal δ)
    (ab : M.mem α β) (ma : M.mem m α) (first : Grade M Y M.omega τ m)
    (second : Grade M Y M.omega m α) :
    ∃ D, Workshop M Z Y F H τ ρ δ α D L := by
  obtain ⟨wt,_,br,l,r,hi⟩ := w.actual
  obtain ⟨_,_,_,I,x,ei⟩ := l
  obtain ⟨wb,_,_,J,y,ej⟩ := r
  have wm := first.1.1 _ first.2.1 _ wt
  have wa := second.1.1 _ ma _ wm
  have ta := second.1.1 _ ma _ first.2.1
  have z := grade_across y x lz wb ab second
  obtain ⟨D,dc,_,p,q,s,t,_⟩ := grade_lower x y lz ly wm ab z
  have left := narrower_window w.actual.2.2.2.1 ab wa s p ei
  have right := narrower_window w.actual.2.2.2.2.1 ab wa t q ej
  obtain ⟨D',fit⟩ := grade_lower p q lz ly wt ma (grade_across q p lz wa ma first)
  have ar := (ord_mem od w.below).1 _ br _ ab
  refine ⟨D,⟨wt,ta,ar,left,right,hi⟩,w.below,?_,m,D',I,J,first.2.1,ma,fit⟩
  obtain ⟨K,inside,ck,room⟩ := w.room
  have tr := inside.2.2.2.choose_spec.1
  exact ⟨K,inside,tr.hist.transitive (at_top _ _) tr.top _ ck _ dc,
    fun _ a => room _ (x.hist.transitive (at_top _ _) x.top _ dc _ a)⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


