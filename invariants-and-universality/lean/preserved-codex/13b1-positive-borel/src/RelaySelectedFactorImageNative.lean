import RelaySelectedComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private def SelectedFactorIn (M : ZFCModel.{0}) (X P q r k : M.obj) :=
  ∀ x, M.mem x X → ∀ y, M.mem y X →
    (graphIn M X k x y ↔ ∃ f, M.mem f X ∧ ∃ g, M.mem g X ∧
      graphIn M X q f x ∧ graphIn M X r g y ∧ BoundedSeedPull M X P f g)

private theorem selected_factor_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => SelectedFactorIn M X (s 0) (s 1) (s 2) (s 3)) := by
  have xy := graphIn_adm_wide M 16 3 4 5 (by decide) (by decide) (by decide)
  have fx := graphIn_adm_wide M 16 1 6 4 (by decide) (by decide) (by decide)
  have gy := graphIn_adm_wide M 16 2 7 5 (by decide) (by decide) (by decide)
  have uv := graphIn_adm_wide M 16 7 8 9 (by decide) (by decide) (by decide)
  have uz := graphIn_adm_wide M 16 0 8 10 (by decide) (by decide) (by decide)
  have zv := graphIn_adm_wide M 16 6 10 9 (by decide) (by decide) (by decide)
  have pull := (uv.iff ((uz.and zv).some 10)).all 9 |>.all 8
  have both := (fx.and (gy.and pull)).some 7 |>.some 6
  refine ((xy.iff both).all 5 |>.all 4).congr ?_
  intro X s
  simp (disch := decide) only [SelectedFactorIn,BoundedSeedPull,
    Function.update_self,Function.update_of_ne]

/-- Transitivity puts both representatives and both endpoints inside the
model whenever the defining graph tests hold. -/
private theorem selected_factor_iff {X P q r k : M.obj} (tx : M.isTrans X)
    (px : M.mem P X) (qx : M.mem q X) (rx : M.mem r X) (kx : M.mem k X) :
    SelectedFactorIn M X P q r k ↔ SeedFactorCode M P q r k := by
  constructor
  · intro test x y
    constructor
    · intro xy
      have xx := domain_mem_of_graph_in_transitive tx kx xy
      have yx := Emb.edge_mem tx kx xy
      obtain ⟨f,fx,g,gx,qf,rg,pull⟩ :=
        (test _ xx _ yx).mp ((graphIn_iff tx kx xx yx).mpr xy)
      exact ⟨f,g,(graphIn_iff tx qx fx xx).mp qf,(graphIn_iff tx rx gx yx).mp rg,
        (bounded_seed_pull_iff tx px fx gx).mp pull⟩
    · rintro ⟨f,g,qf,rg,pull⟩
      have fx := domain_mem_of_graph_in_transitive tx qx qf
      have gx := domain_mem_of_graph_in_transitive tx rx rg
      have xx := Emb.edge_mem tx qx qf
      have yx := Emb.edge_mem tx rx rg
      exact (graphIn_iff tx kx xx yx).mp ((test _ xx _ yx).mpr
        ⟨f,fx,g,gx,(graphIn_iff tx qx fx xx).mpr qf,(graphIn_iff tx rx gx yx).mpr rg,
        (bounded_seed_pull_iff tx px fx gx).mpr pull⟩)
  · intro code x xx y yx
    rw [graphIn_iff tx kx xx yx,code x y]
    constructor
    · rintro ⟨f,g,qf,rg,pull⟩
      have fx := domain_mem_of_graph_in_transitive tx qx qf
      have gx := domain_mem_of_graph_in_transitive tx rx rg
      exact ⟨f,fx,g,gx,(graphIn_iff tx qx fx xx).mpr qf,(graphIn_iff tx rx gx yx).mpr rg,
        (bounded_seed_pull_iff tx px fx gx).mpr pull⟩
    · rintro ⟨f,fx,g,gx,qf,rg,pull⟩
      exact ⟨f,g,(graphIn_iff tx qx fx xx).mp qf,(graphIn_iff tx rx gx yx).mp rg,
        (bounded_seed_pull_iff tx px fx gx).mp pull⟩

/-- Transfer the factor equation on every pair of target representatives. -/
theorem actual_selected_factor_image {X Y p P q r k : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (px : M.mem P X) (qx : M.mem q X) (rx : M.mem r X) (kx : M.mem k X)
    (code : SeedFactorCode M P q r k) :
    SeedFactorCode M (M.app p P) (M.app p q) (M.app p r) (M.app p k) := by
  let args := push P (push q (push r (M.env k)))
  have inside : ∀ i, i < 4 → M.mem (args i) X := by
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact px
    · exact qx
    · exact rx
    · exact kx
  have src := (selected_factor_iff tx px qx rx kx).mpr code
  exact (selected_factor_iff ty (el.1.2 _ px).1 (el.1.2 _ qx).1 (el.1.2 _ rx).1
    (el.1.2 _ kx).1).mp ((elementary_transfer_parameters el (selected_factor_adm M)
      4 args kx inside).mp src)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
