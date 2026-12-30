import IU13BMountSuccessor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {B φ σ ρ e α N Y L R τ k : M.obj}

/-- The native inner map here is an actual object with the two marks.
Membership in the strict cut is proved from regularity, not assumed. -/
theorem Selected.after_copy (sel : Selected M P A e D ρ φ B σ j α H)
    (src : RegularCut M N α H A) (outer : Elementary M N P j)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair H ρ D)
    (wr : M.mem M.omega ρ) (ra : M.mem ρ A) (a : Local M A)
    (prior : Stage M Y) (r : RegularCut M Y φ L B) (wp : M.mem M.omega φ)
    (lists : HasLists M P P)
    (mt : M.Map τ D B) (ts : M.sub τ σ) (ms : M.Map σ R Y) (fp : M.mem F P)
    (f : Elementary M A (M.app j A) F) (tf : M.sub τ F) (point : M.app F ρ = φ) :
    ∃ U X g s, Next M (M.app j A) B φ F U X g A s e D ρ σ := by
  obtain ⟨top,wt⟩ := regular_image src (src.hist.ord.1 _ drop _ wr) outer sel.stage.trans sn
  obtain ⟨bp,mark⟩ := sel.lower_target ra src.hist outer src.top drop low r
  have lowSource := source_below r prior.toFragment wp prior.countable
  have bt := r.hist.transitive (at_top _ _) r.top
  have mem := (lowSource A e sel.enumerates.1 sel.enumerates.2 a.trans).1
  have at' := bp A mem
  have inside := top.graph sel.stage.toFragment at' sel.register sel.enumerates.1 sel.enumerates.2 fp f.1
  obtain ⟨U,X,g,h⟩ := build_marked (a.up f sel.trans) (top.hist.bounds top.top top.lim)
    (top.lists wt sel.stage.toFragment lists) bt (r.ordinals _ wp) lowSource bp r.ordinals mark inside
  have da := (src.hist.below (at_top _ _) src.top drop low).2
  refine ⟨U,X,g,h.next sel.trans bt lowSource a.trans ra da sel.enumerates.1 sel.enumerates.2 f point ?_⟩
  intro i id'
  have y := mt.2 i id'
  have u := map_at ms (ts _ y.2)
  exact ⟨(map_at f.1 (tf _ y.2)).trans u.symm,u.symm ▸ y.1⟩
end IU13B1.Neeman
