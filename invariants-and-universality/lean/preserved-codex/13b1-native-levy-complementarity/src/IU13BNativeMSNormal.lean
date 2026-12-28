import IU13BNativeMSConstant

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

def NormalMeasure (M : ZFCModel.{0}) (k U : M.obj) : Prop :=
  ∀ g, M.Map g k k → LargePred M U (fun a => M.mem (M.app g a) a) →
    ∃ c, M.mem c k ∧ LargePred M U (fun a => M.app g a = c)

theorem pull_large_pred {k U f I μ : M.obj} (hU : Ultra M k U) (hf : M.Map f k I)
    (hμ : ∀ X, M.mem X μ ↔ M.sub X I ∧ LargePull M k U f X)
    {P : M.obj → Prop} (D : M.obj)
    (hD : ∀ b, M.mem b D ↔ M.mem b I ∧ P b) :
    LargePred M μ P ↔ LargePred M U (fun a => P (M.app f a)) := by
  constructor
  · rintro ⟨X,hX,funX⟩
    obtain ⟨_,Y,hY,eq⟩ := (hμ X).mp hX
    refine ⟨Y,hY,fun a ha => ?_⟩
    obtain ⟨b,fb,hb⟩ := (eq _ (hU.sets _ hY _ ha)).mp ha
    exact (map_at hf fb).symm ▸ funX _ hb
  · rintro ⟨Y,hY,funY⟩
    obtain ⟨B,hB⟩ := pull_rows (M := M) k f D
    have hd : M.mem B U := hU.up _ _ hY (fun a ha => by
      have ak := hU.sets _ hY _ ha
      exact (hB a).mpr ⟨ak,_,(hf.2 _ ak).2,(hD _).mpr ⟨(hf.2 _ ak).1,funY _ ha⟩⟩)
      (fun a ha => ((hB a).mp ha).1)
    exact ⟨D,(hμ _).mpr ⟨fun b hb => ((hD b).mp hb).1,
      (largePull_iff_row hU hB).mpr hd⟩,fun b hb => ((hD b).mp hb).2⟩

theorem normal_measure_from_least {k U f μ : M.obj}
    (hU : Ultra M k U) (hf : M.Map f k k)
    (hμ : ∀ X, M.mem X μ ↔ M.sub X k ∧ LargePull M k U f X)
    (least : ∀ g, M.Map g k k → MeasureLess M U g f → ¬MeasureUnbounded M k U g) :
    NormalMeasure M k μ := by
  intro g hg regr
  obtain ⟨D,d⟩ := M.cut k (M.env g)
    (fun q => ∃ i, M.atPair (q 1) (q 0) i ∧ M.mem i (q 0)) (by sets16410)
  change ∀ b, M.mem b D ↔ M.mem b k ∧ ∃ i, M.atPair g b i ∧ M.mem i b at d
  have d' b : M.mem b D ↔ M.mem b k ∧ M.mem (M.app g b) b := by
    rw [d]
    exact ⟨fun ⟨hb,i,hi,p⟩ => ⟨hb,(map_at hg hi).symm ▸ p⟩,
      fun ⟨hb,p⟩ => ⟨hb,_,(hg.2 _ hb).2,p⟩⟩
  have hr := (pull_large_pred hU hf hμ D d').mp regr
  obtain ⟨H,r⟩ := M.relate k k (push f (M.env g))
    (fun q => ∃ i, M.atPair (q 2) (q 0) i ∧ M.atPair (q 3) i (q 1)) (by sets16410)
  change M.Rel k k H (fun a b => ∃ i, M.atPair f a i ∧ M.atPair g i b) at r
  obtain ⟨hm,eq⟩ := r.map (fun a ha => by
    have fa := hf.2 _ ha
    have ga := hg.2 _ fa.1
    refine ⟨_,ga.1,⟨_,fa.2,ga.2⟩,?_⟩
    rintro b _ ⟨i,hi,gb⟩
    rw [←map_at hf hi] at gb
    exact (map_at hg gb).symm)
  have comp a (ha : M.mem a k) : M.app H a = M.app g (M.app f a) := by
    obtain ⟨i,fi,gi⟩ := eq _ ha
    rw [←map_at hf fi] at gi
    exact (map_at hg gi).symm
  have less : MeasureLess M U H f := by
    obtain ⟨Y,hy,p⟩ := hr
    refine ⟨Y,hy,fun a ha => ?_⟩
    change M.mem (M.app H a) (M.app f a)
    rw [comp _ (hU.sets _ hy _ ha)]
    exact p _ ha
  obtain ⟨c,hc,Y,hy,p⟩ := least_unbounded_regressive_constant hU hm least less
  obtain ⟨C,gC⟩ := M.cut k (push g (M.env c))
    (fun q => M.atPair (q 1) (q 0) (q 2)) (by sets16410)
  change ∀ b, M.mem b C ↔ M.mem b k ∧ M.atPair g b c at gC
  have gC' b : M.mem b C ↔ M.mem b k ∧ M.app g b = c := by
    rw [gC]
    exact ⟨fun ⟨hb,z⟩ => ⟨hb,map_at hg z⟩,fun ⟨hb,e⟩ => ⟨hb,by rw [←e]; exact (hg.2 _ hb).2⟩⟩
  refine ⟨c,hc,(pull_large_pred hU hf hμ C gC').mpr ⟨Y,hy,fun a ha => ?_⟩⟩
  exact (comp _ (hU.sets _ hy _ ha)).symm.trans (p _ ha)

end IU13B1.Large
