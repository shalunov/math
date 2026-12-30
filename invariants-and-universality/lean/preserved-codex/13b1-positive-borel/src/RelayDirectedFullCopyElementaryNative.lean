import RelayDirectedLimitFullElementaryNative
import RelayElementaryCompositionNative
import RelaySeedLosElementaryNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 29000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- An actual copy map commuting with the complete directed diagram is
elementary at every internal arity. No assumption of countable cofinality
of the support stock, and no external formula surrogate. -/
theorem actual_directed_commuting_copy_elementary {I O L J T C B A U T' k i₀ : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J)
    (mount : ActualDirectedLimitMount M I O L J T C B)
    (lm : M.Map L I U) (bd : ∀ i, M.mem i I → M.sub (M.app L i) A)
    (i₀I : M.mem i₀ I) (km : M.Map k T T')
    (stageCopy : ∀ i, M.mem i I → ∃ q, Elementary M (M.app L i) T' q ∧
      ∀ x, M.mem x (M.app L i) → M.app q x = M.app k (M.app (M.app B i) x)) :
    Elementary M T T' k := by
  refine ⟨km,?_,?_⟩
  · intro x y xt yt xy
    obtain ⟨i,u,ii,ui,ux⟩ := mount.cover _ xt
    obtain ⟨j,v,ji,vj,vy⟩ := mount.cover _ yt
    obtain ⟨l,li,il,jl⟩ := dr.directed _ _ ii ji
    obtain ⟨a,ia⟩ := d.arrow _ _ ii li il
    obtain ⟨b,jb⟩ := d.arrow _ _ ji li jl
    have ua := (d.admissible _ _ _ ii li il ia).1.2 _ ui
    have vb := (d.admissible _ _ _ ji li jl jb).1.2 _ vj
    obtain ⟨q,qe,qread⟩ := stageCopy _ li
    have ax := (mount.commute _ _ _ _ ii li il ia ui).trans ux
    have by' := (mount.commute _ _ _ _ ji li jl jb vj).trans vy
    have eq : M.app q (M.app a u) = M.app q (M.app b v) :=
      (qread _ ua.1).trans ((congrArg (M.app k) ax).trans
        (xy.trans ((congrArg (M.app k) by').symm.trans (qread _ vb.1).symm)))
    exact ax.symm.trans ((congrArg (M.app (M.app B l)) (qe.2.1 _ _ ua.1 vb.1 eq)).trans by')
  · intro n nw X Y cx cy a b least s t sx ty fits
    have sm := (cx _).mp sx
    have tm := (cy _).mp ty
    obtain ⟨i,u,ii,_,um,uc⟩ := actual_directed_limit_mount_internal_tuple dr d mount lm bd nw i₀I sm
    have bm := actual_directed_limit_mount_elementary dr d mount lm bd ii
    obtain ⟨q,qe,qread⟩ := stageCopy _ ii
    obtain ⟨D,dc⟩ := M.map_space n (M.app L i)
    obtain ⟨a',toD,toY⟩ := least_closed_factors cx dc cy least
    have fromD : ∀ H, Closed M n (M.app L i) T D X H → M.atPair H a' a := by
      intro H h
      obtain ⟨H',hh,swap⟩ := actual_closed_relation_swap h
      exact (swap _ _).mp (toD _ hh)
    have ud := (dc _).mpr um
    have eqx := bm.2.2 _ nw _ _ dc cx _ _ fromD _ _ ud sx (fun j jj => (uc _ jj).symm)
    have eqy := qe.2.2 _ nw _ _ dc cy _ _ toY _ _ ud ty (by
      intro j jj
      rw [fits _ jj,← uc _ jj,qread _ (um.2 _ jj).1])
    exact eqx.symm.trans eqy

end IU13B2.Dyadic.InternalTree.Loom
