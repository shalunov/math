import IU13BNativeMSActualOldRoster

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large
variable {M : ZFCModel.{0}}

def DefMSPartial (M : ZFCModel.{0}) (q k t a b w one zero : M.obj) :=
  M.sub a k ∧ SupportMap M b k w ∧
  (∀ j, M.mem j k → (M.mem j a ↔ ∃ x, PairAt M q t j one x)) ∧
  ∀ j x, M.mem j k → M.atPair b j x →
    (∃ y, PairAt M q t j y x) ∨ (¬∃ y z, PairAt M q t j y z) ∧ x = zero

def DefMSPassing (M : ZFCModel.{0}) (F π i q T u w one zero s : M.obj) :=
  M.mem s F ∧ ∃ l, M.mem l w ∧ SupportMap M s l w ∧
    ∀ k t a b, M.mem k w → M.sub k l → SupportMap M t k w → M.sub t s →
      DefMSPartial M q k t a b w one zero →
      (∃ o, o = M.ordered k a ∧ M.atPair T o b) ∧
        ObservedGuard M π i w zero u zero zero k a b

theorem def_ms_partial_exact {q k t a b : M.obj} :
    DefMSPartial M q k t a b M.omega M.one M.empty ↔ PartialTape M q k t a b := by
  constructor
  · rintro ⟨a₀,m,b₀,p⟩
    have bm := supportMap_iff.mp m
    exact ⟨a₀,bm,b₀,fun j hj => p _ _ hj (bm.2 _ hj).2⟩
  · intro p
    exact ⟨p.1,supportMap_iff.mpr p.2.1,p.2.2.1,fun j x hj h =>
      (map_at p.2.1 h) ▸ p.2.2.2 _ hj⟩

theorem def_ms_passing_exact {F π i q T u Q s : M.obj}
    (h : PassingWords M F π i q T M.omega M.empty u M.empty M.empty Q) :
    DefMSPassing M F π i q T u M.omega M.one M.empty s ↔ M.mem s Q := by
  rw [h]
  refine and_congr_right (fun _ => exists_congr (fun l => and_congr_right (fun _ =>
    and_congr supportMap_iff ?_)))
  constructor
  · intro g k t a b kw kl tm ts p
    obtain ⟨⟨o,rfl,ob⟩,ok⟩ := g _ _ _ _ kw kl (supportMap_iff.mpr tm) ts (def_ms_partial_exact.mpr p)
    exact ⟨ob,ok⟩
  · intro g k t a b kw kl tm ts p
    obtain ⟨ob,ok⟩ := g _ _ _ _ kw kl (supportMap_iff.mp tm) ts (def_ms_partial_exact.mp p)
    exact ⟨⟨_,rfl,ob⟩,ok⟩

end IU13B1.NativeProjection
