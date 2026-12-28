import IU13BNativeMSSupportWell
import RelayLimitDescendingWitnessNative

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem support_less_object {B U F α : M.obj}
    (scope : ∀ X, M.mem X U → M.sub X B) (hmap : ∀ f, M.mem f F → M.Map f B α) :
    ∃ R, M.Rel F F R (MeasureLess M U) := by
  obtain ⟨R,r⟩ := M.relate F F (M.env U)
    (fun s => ∃ Y, M.mem Y (s 2) ∧ ∀ a, M.mem a Y → ∃ i j,
      M.atPair (s 0) a i ∧ M.atPair (s 1) a j ∧ M.mem i j) (by sets16410)
  change M.Rel F F R (fun f g => ∃ Y, M.mem Y U ∧
    ∀ a, M.mem a Y → ∃ i j, M.atPair f a i ∧ M.atPair g a j ∧ M.mem i j) at r
  refine ⟨R,⟨r.1,fun f g hf hg => (r.2 _ _ hf hg).trans ?_⟩⟩
  constructor
  · rintro ⟨Y,hy,p⟩
    refine ⟨Y,hy,fun a ha => ?_⟩
    obtain ⟨i,j,hi,hj,e⟩ := p _ ha
    simpa only [←map_at (hmap _ hf) hi,←map_at (hmap _ hg) hj] using e
  · rintro ⟨Y,hy,p⟩
    refine ⟨Y,hy,fun a ha => ?_⟩
    have ak := scope _ hy _ ha
    exact ⟨_,_,((hmap _ hf).2 _ ak).2,((hmap _ hg).2 _ ak).2,p _ ha⟩

theorem support_less_internal_wf {k B U F α R : M.obj}
    (fil : PowerFilter M B U) (hU : CompleteOn M k U) (scope : ∀ X, M.mem X U → M.sub X B)
    (hk : M.mem M.omega k)
    (hmap : ∀ f, M.mem f F → M.Map f B α)
    (hR : M.Rel F F R (MeasureLess M U)) : InternallyWellFounded M F R := by
  by_contra bad
  obtain ⟨B,s,sub,sm,desc⟩ := internal_descending_sequence bad
  have sf : M.Map s M.omega F := ⟨sm.1,fun n hn => ⟨sub _ (sm.2 _ hn).1,(sm.2 _ hn).2⟩⟩
  exact no_internal_support_descent fil hU scope hk sf hmap (fun n hn =>
    (hR.2 _ _ (sf.2 _ (M.laws.infinity.1.2 _ hn)).1 (sf.2 _ hn).1).mp (desc _ hn))

end IU13B1.Large
