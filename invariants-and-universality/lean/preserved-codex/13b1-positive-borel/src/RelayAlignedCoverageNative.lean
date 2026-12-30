import RelayAlignedRigidNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

/-- Onto enumerations move to onto enumerations. The countable-index
specialization below also uses that the embedding fixes each index. -/
theorem actual_aligned_image_onto {X Y j D A u : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ax : M.mem A X) (ux : M.mem u X)
    (um : M.Map u D A) (uo : M.Onto u D A) :
    M.Onto (M.app j u) (M.app j D) (M.app j A) := by
  have adm : Adm M (fun Z q => ∀ y, M.mem y Z → M.mem y (q 1) →
      ∃ n, M.mem n Z ∧ M.mem n (q 0) ∧ graphIn M Z (q 2) n y) := by
    have a := graphIn_adm M 2 4 3 (by decide) (by decide) (by decide)
    refine (((Emb.member M 3 1).imp (((Emb.member M 4 0).and a).some 4)).all 3).congr ?_
    intro Z q
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have moved := (el.transfer3 adm dx ax ux).mp (by
    intro y yx ya
    obtain ⟨n,nd,rfl⟩ := uo _ ya
    exact ⟨_,tx _ dx _ nd,nd,(graphIn_iff tx ux (tx _ dx _ nd) yx).mpr (um.2 _ nd).2⟩)
  intro y ya
  have yy := ty _ (el.1.2 _ ax).1 _ ya
  obtain ⟨n,ny,nd,atn⟩ := moved _ yy ya
  have jm := elementary_literal_map_image el tx ty dx ax ux um
  exact ⟨n,nd,map_at jm ((graphIn_iff ty (el.1.2 _ ux).1 ny yy).mp atn)⟩

/-- Surjectivity of j restricted to A, with no assumptions about j on
other elements of the predecessor. -/
theorem actual_aligned_covered {X Y j A u : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wx : M.mem M.omega X) (ax : M.mem A X) (ux : M.mem u X)
    (um : M.Map u M.omega A) (uo : M.Onto u M.omega A) :
    M.Onto j A (M.app j A) := by
  obtain ⟨fixω,fix⟩ := actual_selected_omega_fixed el tx ty wx
  have onto := actual_aligned_image_onto el tx ty wx ax ux um uo
  have jm := elementary_literal_map_image el tx ty wx ax ux um
  intro y ya
  obtain ⟨n,nw,rfl⟩ := onto _ ya
  rw [fixω] at nw
  have un := um.2 _ nw
  have en := elementary_atPair_image el tx ty ux (tx _ wx _ nw) (tx _ ax _ un.1) un.2
  rw [fix _ nw] at en
  exact ⟨_,un.1,(map_at jm en).symm⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
