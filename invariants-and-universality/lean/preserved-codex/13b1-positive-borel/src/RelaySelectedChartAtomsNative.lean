import RelaySelectedChosenIssuerNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Atomic agreement for two arbitrary chart ranges. The two ranges
are compared at a common support, without a transitivity assumption. -/
theorem actual_selected_chart_atoms {I O L J T C B U V Z s t x y : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J)
    (mt : ActualDirectedLimitMount M I O L J T C B)
    (mt' : ActualDirectedLimitMount M I O L J U V Z)
    (si : M.mem s I) (ti : M.mem t I) (xs : M.mem x (M.app L s)) (yt : M.mem y (M.app L t))
    (b : Bool) :
    testAt M b (M.app (M.app B s) x) (M.app (M.app B t) y) ↔
      testAt M b (M.app (M.app Z s) x) (M.app (M.app Z t) y) := by
  obtain ⟨r,ri,sr,tr⟩ := dr.directed _ _ si ti
  obtain ⟨g,sg⟩ := d.arrow _ _ si ri sr
  obtain ⟨h,th⟩ := d.arrow _ _ ti ri tr
  have gx := ((d.admissible _ _ _ si ri sr sg).1.2 _ xs).1
  have hy := ((d.admissible _ _ _ ti ri tr th).1.2 _ yt).1
  have compare {A G W} (m : ActualDirectedLimitMount M I O L J A G W) :
      testAt M b (M.app g x) (M.app h y) ↔
        testAt M b (M.app (M.app W s) x) (M.app (M.app W t) y) := by
    have a := m.stage _ ri
    have atom := a.2 _ _ _ _ (a.1.map.2 _ gx).2 (a.1.map.2 _ hy).2
    rw [m.commute _ _ _ _ si ri sr sg xs,m.commute _ _ _ _ ti ri tr th yt] at atom
    cases b
    · exact atom.2
    · exact atom.1
  exact (compare mt).symm.trans (compare mt')

end IU13B2.Dyadic.InternalTree.Loom.RankSets
