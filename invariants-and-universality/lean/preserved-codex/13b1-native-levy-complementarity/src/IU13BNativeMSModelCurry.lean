import IU13BNativeMSCandidateStage

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DefTensorRow (M : ZFCModel.{0}) (F i J f : M.obj) :=
  ∀ j v, M.mem j J → M.atPair f j v →
    ∃ p, p = M.ordered i j ∧ M.atPair F p v

theorem actual_model_curry {I J P V F : M.obj}
    (prod : M.Product I J P) (fm : M.Map F P V) :
    ∃ Z G, M.Map G I Z ∧
      ∀ i, M.mem i I → M.Map (M.app G i) J V ∧
      ∀ j, M.mem j J → M.app (M.app G i) j = M.app F (M.ordered i j) := by
  obtain ⟨Z,z⟩ := M.map_space J V
  have ex i (ii : M.mem i I) : ∃ f, M.Map f J V ∧ DefTensorRow M F i J f := by
    obtain ⟨R,r⟩ := M.relate J V (push i (M.env F))
      (fun s => ∃ p, p = M.ordered (s 2) (s 0) ∧ M.atPair (s 3) p (s 1)) (by sets16410)
    change M.Rel J V R (fun j v => ∃ p, p = M.ordered i j ∧ M.atPair F p v) at r
    obtain ⟨rm,read⟩ := r.map (by
      intro j jj
      have h := fm.2 _ ((prod _).mpr ⟨_,_,ii,jj,rfl⟩)
      exact ⟨_,h.1,⟨_,rfl,h.2⟩,fun _ _ ⟨_,rfl,h⟩ => (map_at fm h).symm⟩)
    refine ⟨R,rm,fun j v jj jv => ?_⟩
    exact (map_at rm jv) ▸ read _ jj
  obtain ⟨R,r⟩ := M.relate I Z (push F (M.env J))
    (fun s => DefTensorRow M (s 2) (s 0) (s 3) (s 1)) (by unfold DefTensorRow; sets16410)
  change M.Rel I Z R (fun i f => DefTensorRow M F i J f) at r
  obtain ⟨G,gm,gr⟩ := select r (by
    intro i ii
    obtain ⟨f,h,p⟩ := ex _ ii
    exact ⟨f,(z _).mpr h,p⟩)
  refine ⟨Z,G,gm,fun i ii => ?_⟩
  have h := (z _).mp (gm.2 _ ii).1
  exact ⟨h,fun j jj => by
    obtain ⟨p,rfl,e⟩ := gr _ ii _ _ jj (h.2 _ jj).2
    exact (map_at fm e).symm⟩

end IU13B1.Large
