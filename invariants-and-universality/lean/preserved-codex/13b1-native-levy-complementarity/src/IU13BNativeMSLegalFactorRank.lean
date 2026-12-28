import IU13BNativeMSLegalRankArray

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_legal_rank_descends_in_factor
    {k θ Y Y' U U' C C' R R' T T' L L' p f h f' i j rank : M.obj}
    (ok : M.Ordinal k) (wk : M.mem M.omega k)
    (lower : OrdPowerPresentation M Y U θ R T L)
    (upper : OrdPowerPresentation M Y' U' θ R' T' L')
    (pm : M.Map p Y' Y) (measure : MeasuresBy M Y' Y U' U p)
    (cmp : CompleteOn M k U')
    (scope : ∀ B, M.mem B U' → M.sub B Y')
    (cU : M.mem C U) (c'U : M.mem C' U')
    (cY : M.sub C Y)
    (fR : M.mem f R) (f'R : M.mem f' R')
    (fr : ∀ b, M.mem b C → M.app f b = M.app rank (M.ordered i b))
    (fr' : ∀ b, M.mem b C' → M.app f' b = M.app rank (M.ordered j b))
    (desc : ∀ b, M.mem b C' → M.mem (M.app p b) C →
      M.mem (M.app rank (M.ordered j b)) (M.app rank (M.ordered i (M.app p b))))
    (factor : ∀ a a', M.mem a R → M.mem a' R' → PullFunction M Y' p a a' →
      M.app h (M.app L a) = M.app L' a') :
    M.mem (M.app L' f') (M.app h (M.app L f)) := by
  obtain ⟨D,d⟩ := M.cut Y' (push p (M.env C))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.mem y (s 2)) (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a Y' ∧ ∃ y, M.atPair p a y ∧ M.mem y C at d
  have dU := (measure _ _ cY d).mpr cU
  have eD : LargePred M U' (fun a => M.mem (M.app p a) C) := by
    refine ⟨D,dU,fun a ad => ?_⟩
    obtain ⟨_,b,pb,bc⟩ := (d _).mp ad
    exact (map_at pm pb).symm ▸ bc
  have eC : LargePred M U' (fun a => M.mem a C') := ⟨C',c'U,fun _ t => t⟩
  obtain ⟨B,bU,br⟩ := support_large_both ok wk cmp eC eD
  obtain ⟨v,vm,law⟩ := internal_map_compose pm ((lower.maps _).mp fR)
  have vv := (upper.maps _).mpr vm
  have pp : PullFunction M Y' p f v :=
    (def_pull_function_iff pm ((lower.maps _).mp fR) vm).mpr law
  rw [factor _ _ fR vv pp]
  apply (upper.less _ _ f'R vv).mpr
  refine ⟨B,bU,fun a ab => ?_⟩
  have ac := br _ ab
  change M.mem (M.app f' a) (M.app v a)
  rw [law _ (scope _ bU _ ab),fr _ ac.2,fr' _ ac.1]
  exact desc _ ac.1 ac.2

end IU13B1.Large
