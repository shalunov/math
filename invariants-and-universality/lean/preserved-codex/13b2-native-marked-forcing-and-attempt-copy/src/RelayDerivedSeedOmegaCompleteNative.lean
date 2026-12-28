import RelaySeedIntrinsicWFNative
import RelayFiniteFactorCopyRostersNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

def FamilyHasCommonPoint (M : ZFCModel.{0}) (X W D S : M.obj) :=
  ∃ i, M.mem i X ∧ M.mem i D ∧ ∀ n, M.mem n X → M.mem n W →
    ∃ A, M.mem A X ∧ graphIn M X S n A ∧ M.mem i A

theorem family_has_common_adm (M : ZFCModel.{0}) :
    Emb.Adm M (fun X s => FamilyHasCommonPoint M X (s 0) (s 1) (s 2)) := by
  have g := graphIn_adm M 2 3 4 (by decide) (by decide) (by decide)
  refine ((Emb.member M 5 1).and
    (((Emb.member M 3 0).imp ((g.and (Emb.member M 5 4)).some 4)).all 3)).some 5 |>.congr ?_
  intro X v
  simp (disch := decide) only [FamilyHasCommonPoint,Function.update_self,Function.update_of_ne]

theorem derived_seed_omega_intersection_bounded {X Y j D z F S : M.obj}
    (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wx : M.mem M.omega X) (dx : M.mem D X) (sx : M.mem S X)
    (seed : M.mem z (M.app j D)) (uf : SeedSection M j D z F)
    (fixW : M.app j M.omega = M.omega)
    (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (sm : M.Map S M.omega F) :
    ∃ i, M.mem i D ∧ ∀ n, M.mem n M.omega → M.mem i (M.app S n) := by
  have sw := (e.1.2 _ sx).1
  have zw := ty _ (e.1.2 _ dx).1 _ seed
  have image : FamilyHasCommonPoint M Y (M.app j M.omega) (M.app j D) (M.app j S) := by
    refine ⟨z,zw,seed,?_⟩
    intro n ny nw
    rw [fixW] at nw
    have nx := tx _ wx _ nw
    have ax := Emb.edge_mem tx sx (sm.2 _ nw).2
    have g := (graphIn_iff tx sx nx ax).mpr (sm.2 _ nw).2
    have gi := (e.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide)) sx nx ax).mp g
    rw [fix _ nw] at gi
    exact ⟨_,(e.1.2 _ ax).1,gi,((uf _).mp (sm.2 _ nw).1).2⟩
  obtain ⟨i,_,di,read⟩ := (e.transfer3 (family_has_common_adm M) wx dx sx).mpr image
  refine ⟨i,di,?_⟩
  intro n nw
  have nx := tx _ wx _ nw
  obtain ⟨A,ax,g,ia⟩ := read _ nx nw
  exact (map_at sm ((graphIn_iff tx sx nx ax).mp g)).symm ▸ ia

theorem derived_seed_omega_intersection {X Y j D z F : M.obj}
    (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wx : M.mem M.omega X) (dx : M.mem D X)
    (seed : M.mem z (M.app j D)) (uf : SeedSection M j D z F)
    (fixW : M.app j M.omega = M.omega)
    (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (inside : ∀ S, M.Map S M.omega F → M.mem S X) :
    SeedOmegaIntersection M D F := by
  intro S sm
  exact derived_seed_omega_intersection_bounded e tx ty wx dx (inside _ sm) seed uf fixW fix sm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
