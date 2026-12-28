import IU13BNativeMSPackedWitnessIndices
import IU13BNativeMSIndexedFactors

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large
variable {M : ZFCModel.{0}}

/-- The edges selected by one original internal witness are a genuine
model-coded graph, not an externally indexed choice of factor maps. -/
theorem actual_indexed_witness_adjacent_edge_stream
    {B Edge Dom V : M.obj}
    (bm : M.Map B M.omega M.omega) (em : M.Map Edge Dom V)
    (all : ∀ i, M.mem i M.omega →
      M.mem (M.ordered (M.app B i) (M.app B (M.succ i))) Dom) :
    ∃ A E, M.Map A M.omega Dom ∧ M.Map E M.omega V ∧
      ∀ i, M.mem i M.omega →
        M.app A i = M.ordered (M.app B i) (M.app B (M.succ i)) ∧
        M.atPair Edge (M.app A i) (M.app E i) := by
  obtain ⟨A,r⟩ := M.relate M.omega Dom (M.env B)
    (fun s => ∃ j a b, j = M.succ (s 0) ∧ M.atPair (s 2) (s 0) a ∧
      M.atPair (s 2) j b ∧ s 1 = M.ordered a b)
    (by sets16410)
  change M.Rel M.omega Dom A (fun i u => ∃ j a b, j = M.succ i ∧
    M.atPair B i a ∧ M.atPair B j b ∧ u = M.ordered a b) at r
  obtain ⟨am,ar⟩ := r.map (by
    intro i iw
    have sw := M.laws.infinity.1.2 _ iw
    refine ⟨_,all _ iw,⟨_,_,_,rfl,(bm.2 _ iw).2,(bm.2 _ sw).2,rfl⟩,?_⟩
    intro x _ h
    obtain ⟨j,a,b,rfl,ia,jb,rfl⟩ := h
    rw [←map_at bm ia,←map_at bm jb])
  obtain ⟨E,ef,er⟩ := internal_map_compose am em
  refine ⟨A,E,am,ef,fun i iw => ?_⟩
  obtain ⟨j,a,b,rfl,ia,jb,eq⟩ := ar _ iw
  exact ⟨eq.trans (congrArg₂ M.ordered (map_at bm ia).symm (map_at bm jb).symm),
    (er _ iw).symm ▸ (em.2 _ (am.2 _ iw).1).2⟩

end IU13B1.NativeProjection
