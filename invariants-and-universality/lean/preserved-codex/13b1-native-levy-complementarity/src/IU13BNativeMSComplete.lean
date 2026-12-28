import IU13BNativeMSPush
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}}

theorem push_measure_complete {k U I f μ d g : M.obj}
    (hU : Ultra M k U) (hf : M.Map f k I)
    (hμ : ∀ X, M.mem X μ ↔ M.sub X I ∧ LargePull M k U f X)
    (hd : M.mem d k) (hg : M.Map g d μ) :
    ∃ Y, M.mem Y μ ∧ ∀ j, M.mem j d → M.sub Y (M.app g j) := by
  obtain ⟨R,hR⟩ := M.relate d U (push k (push f (M.env g)))
    (fun s => ∀ a, M.mem a (s 2) →
      (M.mem a (s 1) ↔ ∃ b X, M.atPair (s 3) a b ∧
        M.atPair (s 4) (s 0) X ∧ M.mem b X)) (by int16410)
  change M.Rel d U R (fun j Z => ∀ a, M.mem a k →
    (M.mem a Z ↔ ∃ b X, M.atPair f a b ∧ M.atPair g j X ∧ M.mem b X)) at hR
  obtain ⟨h,hh,hpull⟩ := select hR (fun j hj => by
    obtain ⟨_,Z,hZ,hpoint⟩ := (hμ _).mp (hg.2 _ hj).1
    refine ⟨Z,hZ,fun a ha => (hpoint a ha).trans ?_⟩
    constructor
    · rintro ⟨b,hb,hm⟩
      exact ⟨b,_,hb,(hg.2 _ hj).2,hm⟩
    · rintro ⟨b,X,hb,hjX,hm⟩
      exact ⟨b,hb,map_at hg hjX ▸ hm⟩)
  obtain ⟨Z,hZ,hsub⟩ := hU.complete _ _ hd hh
  obtain ⟨Y,hY⟩ := M.cut I (push Z (M.env f))
    (fun s => ∃ a, M.mem a (s 1) ∧ M.atPair (s 2) a (s 0)) (by int16410)
  change ∀ b, M.mem b Y ↔ M.mem b I ∧ ∃ a, M.mem a Z ∧ M.atPair f a b at hY
  obtain ⟨B,hB⟩ := pull_rows (M := M) k f Y
  have hBZ : M.mem B U := hU.up Z B hZ (fun a ha => by
    have ha' := hU.sets _ hZ a ha
    have ft := hf.2 a ha'
    exact (hB a).mpr ⟨ha',_,ft.2,(hY _).mpr ⟨ft.1,a,ha,ft.2⟩⟩)
    (fun a ha => ((hB a).mp ha).1)
  refine ⟨Y,(hμ _).mpr ⟨fun b hb => ((hY b).mp hb).1,
    (largePull_iff_row hU hB).mpr hBZ⟩,?_⟩
  intro j hj b hb
  obtain ⟨_,a,ha,hfba⟩ := (hY b).mp hb
  have ak := hU.sets _ hZ a ha
  obtain ⟨b',X,hbf,hgX,hXm⟩ := (hpull j hj a ak).mp (hsub _ hj _ ha)
  have eb := (map_at hf hfba).symm.trans (map_at hf hbf)
  have eX := map_at hg hgX
  simpa only [eb,eX] using hXm

end IU13B1.Large
