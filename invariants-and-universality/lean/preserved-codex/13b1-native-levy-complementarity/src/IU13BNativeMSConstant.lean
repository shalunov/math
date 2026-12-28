import IU13BNativeMSLeast

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem bounded_map_constant {k U g : M.obj}
    (hU : Ultra M k U) (mg : M.Map g k k)
    (bounded : ¬MeasureUnbounded M k U g) :
    ∃ c, M.mem c k ∧ LargePred M U (fun a => M.app g a = c) := by
  classical
  unfold MeasureUnbounded at bounded
  push Not at bounded
  obtain ⟨d,hd,hl⟩ := bounded
  obtain ⟨X,s⟩ := M.cut k (push g (M.env d))
    (fun q => ∃ b, M.atPair (q 1) (q 0) b ∧ M.mem b (q 2)) (by sets16410)
  change ∀ a, M.mem a X ↔ M.mem a k ∧ ∃ b, M.atPair g a b ∧ M.mem b d at s
  have small (a) (ha : M.mem a X) : M.mem (M.app g a) d := by
    obtain ⟨_,b,hb,bd⟩ := (s a).mp ha
    exact map_at mg hb ▸ bd
  have hX : M.mem X U := by
    rcases hU.decide X (fun a ha => ((s a).mp ha).1) with hx | ⟨Y,hY,opp⟩
    · exact hx
    · exact (hl ⟨Y,hY,fun a ha p =>
        opp _ ha ((s a).mpr ⟨hU.sets _ hY _ ha,_,(mg.2 _ (hU.sets _ hY _ ha)).2,p⟩)⟩).elim
  obtain ⟨R,r⟩ := M.relate d k (M.env g)
    (fun q => M.atPair (q 2) (q 1) (q 0)) (by sets16410)
  change M.Rel d k R (fun b a => M.atPair g a b) at r
  obtain ⟨Y,hY,t⟩ := hU.homogeneous d hd R
  obtain ⟨Z,hZ,zx,zy⟩ := hU.inter _ _ hX hY
  obtain ⟨a,ha,_⟩ := hU.free _ hZ M.empty
  have ak := hU.sets _ hZ _ ha
  refine ⟨M.app g a,(mg.2 _ ak).1,Z,hZ,fun b hb => ?_⟩
  have cd := small a (zx _ ha)
  have ra := (r.2 _ _ cd ak).mpr (mg.2 _ ak).2
  have rb := (t _ cd _ _ (zy _ ha) (zy _ hb)).mp ra
  exact map_at mg ((r.2 _ _ cd (hU.sets _ hZ _ hb)).mp rb)

theorem least_unbounded_regressive_constant {k U f g : M.obj}
    (hU : Ultra M k U) (mg : M.Map g k k)
    (least : ∀ g, M.Map g k k → MeasureLess M U g f → ¬MeasureUnbounded M k U g)
    (reg : MeasureLess M U g f) :
    ∃ c, M.mem c k ∧ LargePred M U (fun a => M.app g a = c) :=
  bounded_map_constant hU mg (least _ mg reg)

end IU13B1.Large
