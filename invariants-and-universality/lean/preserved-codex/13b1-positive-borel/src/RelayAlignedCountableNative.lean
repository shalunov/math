import RelayAlignedCoverageNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- An onto elementary graph between transitive sets fixes each member. -/
theorem actual_aligned_onto_rigid {A T f : M.obj}
    (ta : M.isTrans A) (tt : M.isTrans T)
    (el : Elementary M A T f) (onto : M.Onto f A T) :
    T = A ∧ ∀ x, M.mem x A → M.app f x = x := by
  have rel : M.Rel A T f (M.atPair f) :=
    ⟨(LevyGraph.of_map el.1).1,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨eq,id⟩ := actual_selected_rigid ta tt rel (fun _ xa => ⟨_,el.1.2 _ xa⟩) (by
    intro y yt
    obtain ⟨x,xa,rfl⟩ := onto _ yt
    exact ⟨_,xa,(el.1.2 _ xa).2⟩) (by
    intro x y z u xa _ za _ xy zu
    rw [← map_at el.1 xy,← map_at el.1 zu]
    exact (el.mem_iff xa za).symm)
  exact ⟨eq.symm,fun _ xa => (id _ _ xa (el.1.2 _ xa).1 (el.1.2 _ xa).2).symm⟩

/-- An enumeration inside the issuer's source rank forces the selected
quotient to have no new points. This does not apply to a new enumeration
in an outer model when the issuer is restricted to the old rank. -/
theorem actual_aligned_countable
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f u : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ)) (ta : M.isTrans A)
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (um : M.Map u M.omega A) (uo : M.Onto u M.omega A) :
    T = A ∧ ∀ x, M.mem x A → M.app f x = x := by
  have r := o.rank
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← r.agree v θo (below_top δθ) (at_top _ _)]
    exact r.mono θo (at_top _ _) δθ
  have wx := rank_omega_mem h v
  have onto := actual_aligned_covered o.strength (r.trans θo (at_top _ _)) o.transitive
    (inc _ wx) (inc _ ax) (inc _ (rank_map_mem h v wx ax um)) um uo
  obtain ⟨U,c,sub,_,co,_,_,read⟩ := o.collapse
  apply actual_aligned_onto_rigid ta o.target o.arrow
  intro y yt
  obtain ⟨w,wu,rfl⟩ := co _ yt
  obtain ⟨x,xa,rfl⟩ := onto _ (sub _ wu)
  exact ⟨x,xa,(read _ xa).2⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
