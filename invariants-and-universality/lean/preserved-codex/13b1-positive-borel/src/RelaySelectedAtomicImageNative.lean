import RelaySelectedComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private def SelectedAtomicIn (M : ZFCModel.{0}) (X f : M.obj) :=
  ∀ x, M.mem x X → ∀ y, M.mem y X → ∀ u, M.mem u X → ∀ v, M.mem v X →
    graphIn M X f x u → graphIn M X f y v →
      (x = y ↔ u = v) ∧ (M.mem x y ↔ M.mem u v)

private theorem selected_atomic_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => SelectedAtomicIn M X (q 0)) := by
  have xu := graphIn_adm_wide M 16 0 3 5 (by decide) (by decide) (by decide)
  have yv := graphIn_adm_wide M 16 0 4 6 (by decide) (by decide) (by decide)
  have eq := (Emb.equal M 3 4).iff (Emb.equal M 5 6)
  have mem := (Emb.member M 3 4).iff (Emb.member M 5 6)
  refine ((xu.imp (yv.imp (eq.and mem))).all 6 |>.all 5 |>.all 4 |>.all 3).congr ?_
  intro X q
  simp (disch := decide) only [SelectedAtomicIn,Function.update_self,Function.update_of_ne]

/-- Transfer atomicity to the entire image graph, including pairs whose
entries need not be images under the elementary embedding. -/
theorem actual_selected_atomic_image {X Y p D A f : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ax : M.mem A X) (fx : M.mem f X)
    (atom : AttemptAtomic M f D A) :
    AttemptAtomic M (M.app p f) (M.app p D) (M.app p A) := by
  have src : SelectedAtomicIn M X f := by
    intro x xx y yx u ux v vx xu yv
    exact atom.2 _ _ _ _ ((graphIn_iff tx fx xx ux).mp xu) ((graphIn_iff tx fx yx vx).mp yv)
  have dst : SelectedAtomicIn M Y (M.app p f) :=
    (el.transfer3 (selected_atomic_adm M) fx fx fx).mp src
  refine ⟨LevyGraph.of_map (elementary_literal_map_image el tx ty dx ax fx atom.1.map),?_⟩
  intro x y u v xu yv
  have fy := (el.1.2 _ fx).1
  have xy := domain_mem_of_graph_in_transitive ty fy xu
  have yy := domain_mem_of_graph_in_transitive ty fy yv
  have uy := Emb.edge_mem ty fy xu
  have vy := Emb.edge_mem ty fy yv
  exact dst _ xy _ yy _ uy _ vy ((graphIn_iff ty fy xy uy).mpr xu)
    ((graphIn_iff ty fy yy vy).mpr yv)

/-- Transfer a comparison square as a graph identity before evaluating
at an arbitrary point of the image domain. -/
theorem actual_selected_composition_image {X Y p D E A f g k : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ex : M.mem E X) (ax : M.mem A X)
    (fx : M.mem f X) (gx : M.mem g X) (kx : M.mem k X)
    (fm : M.Map f D E) (gm : M.Map g E A) (km : M.Map k D A)
    (co : ∀ i, M.mem i D → M.app k i = M.app g (M.app f i)) :
    ∀ i, M.mem i (M.app p D) →
      M.app (M.app p k) i = M.app (M.app p g) (M.app (M.app p f) i) := by
  obtain ⟨r,rm,read⟩ := actual_seed_pull_function fm gm
  have eq : r = k := M.map_ext rm km fun i id' =>
    (seed_pull_function_read fm gm rm read id').trans (co i id').symm
  subst r
  have moved := elementary_bounded_seed_pull_image el tx ty fx gx kx read
  exact fun _ ii => seed_pull_function_read
    (elementary_literal_map_image el tx ty dx ex fx fm)
    (elementary_literal_map_image el tx ty ex ax gx gm)
    (elementary_literal_map_image el tx ty dx ax kx km) moved ii

end IU13B2.Dyadic.InternalTree.Loom.RankSets
