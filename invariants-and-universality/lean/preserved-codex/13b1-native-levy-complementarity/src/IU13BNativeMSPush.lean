import IU13B1Measure

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}}

def LargePull (M : ZFCModel.{u}) (k U f X : M.obj) : Prop :=
  ∃ Y, M.mem Y U ∧ ∀ a, M.mem a k →
    (M.mem a Y ↔ ∃ b, M.atPair f a b ∧ M.mem b X)


theorem push_measure_object (k U I f : M.obj) : ∃ μ, ∀ X, M.mem X μ ↔
    M.sub X I ∧ LargePull M k U f X := by
  obtain ⟨μ,h⟩ := M.cut (M.power I) (push k (push U (M.env f)))
    (fun s => ∃ Y, M.mem Y (s 2) ∧ ∀ a, M.mem a (s 1) →
      (M.mem a Y ↔ ∃ b, M.atPair (s 3) a b ∧ M.mem b (s 0))) (by int16410)
  refine ⟨μ,fun X => ?_⟩
  rw [h, M.laws.power_spec]
  exact Iff.rfl

theorem push_measure_total {k U I f μ : M.obj}
    (hU : Ultra M k U) (hf : M.Map f k I)
    (hμ : ∀ X, M.mem X μ ↔ M.sub X I ∧ LargePull M k U f X) :
    M.mem I μ := by
  obtain ⟨Y,hY⟩ := hU.nonempty
  refine (hμ _).mpr ⟨fun _ h => h,k,hU.up Y k hY (hU.sets _ hY) (fun _ h => h),?_⟩
  intro a ha
  exact ⟨fun _ => ⟨_,(hf.2 _ ha).2,(hf.2 _ ha).1⟩,fun _ => ha⟩

theorem pull_rows (k f X : M.obj) : ∃ Y, ∀ a, M.mem a Y ↔
    M.mem a k ∧ ∃ b, M.atPair f a b ∧ M.mem b X := by
  obtain ⟨Y,h⟩ := M.cut k (push f (M.env X))
    (fun s => ∃ b, M.atPair (s 1) (s 0) b ∧ M.mem b (s 2)) (by int16410)
  exact ⟨Y,h⟩

theorem largePull_iff_row {k U f X Y : M.obj} (hU : Ultra M k U)
    (hY : ∀ a, M.mem a Y ↔ M.mem a k ∧ ∃ b, M.atPair f a b ∧ M.mem b X) :
    LargePull M k U f X ↔ M.mem Y U := by
  constructor
  · rintro ⟨Z,hZ,rows⟩
    exact hU.up Z Y hZ (fun a ha => (hY _).mpr
      ⟨hU.sets _ hZ a ha,(rows _ (hU.sets _ hZ a ha)).mp ha⟩)
      (fun a ha => ((hY a).mp ha).1)
  · intro hy
    exact ⟨Y,hy,fun a ha => (hY a).trans (and_iff_right ha)⟩

theorem pull_decide {k U I f X : M.obj} (hU : Ultra M k U)
    (hf : M.Map f k I) : ∃ Y, (∀ b, M.mem b Y ↔ M.mem b I ∧ ¬M.mem b X) ∧
    (LargePull M k U f X ∨ LargePull M k U f Y) := by
  obtain ⟨Y,hy⟩ := M.cut I (M.env X) (fun s => ¬M.mem (s 0) (s 1)) (by int16410)
  change ∀ b, M.mem b Y ↔ M.mem b I ∧ ¬M.mem b X at hy
  obtain ⟨Z,hz⟩ := pull_rows (M := M) k f X
  refine ⟨Y,hy,?_⟩
  rcases hU.decide Z (fun a ha => ((hz a).mp ha).1) with hzU | ⟨W,hw,hd⟩
  · exact Or.inl ((largePull_iff_row hU hz).mpr hzU)
  · obtain ⟨B,hb⟩ := pull_rows (M := M) k f Y
    refine Or.inr ((largePull_iff_row hU hb).mpr
      (hU.up W B hw ?_ (fun a ha => ((hb _).mp ha).1)))
    intro a ha
    have ak := hU.sets _ hw _ ha
    have fpair := hf.2 a ak
    exact (hb a).mpr ⟨ak,_,fpair.2,(hy _).mpr ⟨fpair.1,fun hX =>
      hd a ha ((hz a).mpr ⟨ak,_,fpair.2,hX⟩)⟩⟩

end IU13B1.Large
