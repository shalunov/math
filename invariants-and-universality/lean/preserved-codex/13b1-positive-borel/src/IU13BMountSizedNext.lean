import IU13BMountSizedHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

variable {τ f : M.obj}

theorem Anchored.sized_next (sel : Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α U)
    (src : RegularCut M N α U A) (outer : Elementary M N P j)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (prior : Stocked M X) (issuer : Elementary M Y X σ)
    (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ) (sy : M.mem (M.succ ρ) Y)
    (bp : M.mem (M.app σ D) P) (ep : M.mem f P)
    (mf : M.Map f (M.app σ ρ) (M.app σ D)) (of' : M.Onto f (M.app σ ρ) (M.app σ D))
    (m : M.Map τ D (M.app σ D)) (ts : M.sub τ σ)
    (fp : M.mem F P) (el : Elementary M A (M.app j A) F) (tf : M.sub τ F)
    (point : M.app F ρ = M.app σ ρ) :
    ∃ V B g s, Next M (M.app j A) (M.app σ D) (M.app σ ρ) F V B g A s e D ρ σ ∧ M.mem V P ∧
      ∃ d, M.mem d P ∧ M.Map d (M.app σ ρ) V ∧ M.Onto d (M.app σ ρ) V := by
  have wa := src.hist.ord.1 _ drop _ wr
  have wn := src.hist.trans _ src.hist.height _ wa
  have a := src.relative_local (sel.stage.toLocal.down outer src.hist.trans wn) wa
  obtain ⟨r,w⟩ := regular_image old wr issuer prior.trans sy
  obtain ⟨top,wt⟩ := regular_image src wa outer sel.stage.trans sn
  obtain ⟨sub,mark⟩ := sel.toSelected.lower_target sel.height src.hist outer src.top drop low r
  have bs := source_below r prior.toFragment w prior.countable
  have bt := r.hist.transitive (at_top _ _) r.top
  have sa := sub A (bs A e sel.enumerates.1 sel.enumerates.2 a.trans).1
  have inside := top.graph sel.stage.toFragment sa sel.register sel.enumerates.1 sel.enumerates.2 fp el.1
  obtain ⟨V,B,g,h,z⟩ := sized_hull sel.closed sel.strict bp prior r w sub mark inside ep mf of'
    (a.up el sel.trans) (top.hist.bounds top.top top.lim) (top.lists wt sel.stage.toFragment sel.closed.lists)
  have da := (src.hist.below (at_top _ _) src.top drop low).2
  obtain ⟨s,t⟩ := h.next (σ := σ) sel.trans bt bs a.trans sel.height da sel.enumerates.1 sel.enumerates.2 el point
    (fun i hi => by
      have y := m.2 i hi
      have u := map_at issuer.1 (ts _ y.2)
      exact ⟨(map_at el.1 (tf _ y.2)).trans u.symm,u.symm ▸ y.1⟩)
  exact ⟨_,_,_,_,t,z⟩
end IU13B1.Neeman
