import IU13BNativeMSStageFields

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem packed_stage_field_at {k J Stock F I : M.obj} (s : StageField)
    (fm : M.Map F I Stock)
    (pack : ∀ n, M.mem n I → ∃ A B, PackStage M k M.omega J A B (M.app F n)) :
    ∃ V G, M.Map G I V ∧ ∀ n, M.mem n I →
      StageFieldRead M s (M.app F n) (M.app G n) := by
  have ex n (nw : M.mem n I) : ∃ v, StageFieldRead M s (M.app F n) v := by
    obtain ⟨_,_,i,X,Y,p,ν,y,pν,z,_,e₀,e₁,e₂,e₃,_⟩ := pack _ nw
    exact ⟨_,i,X,Y,p,ν,pν,y,z,e₀,e₁,e₂,e₃,rfl⟩
  obtain ⟨φ,sem⟩ := stage_field_D (M := M) s
  let q := M.env F
  have form n v : φ.holds M.mem (push v (push n q)) ↔
      ∃ z, M.atPair F n z ∧ StageFieldRead M s z v := sem _
  obtain ⟨V,hV⟩ := M.laws.replacement φ q I (by
    intro n nw
    obtain ⟨v,p⟩ := ex _ nw
    refine ⟨v,(form _ _).mpr ⟨_,(fm.2 _ nw).2,p⟩,?_⟩
    intro u w
    obtain ⟨z,fz,zr⟩ := (form _ _).mp w
    rw [←map_at fm fz] at zr
    exact stage_field_unique zr p)
  obtain ⟨G,r⟩ := M.relate I V (M.env F)
    (fun q => ∃ z, M.atPair (q 2) (q 0) z ∧ StageFieldRead M s z (q 1))
    (by
      cases s <;> unfold StageFieldRead StageField.value <;> sets16410)
  change M.Rel I V G (fun n v => ∃ z, M.atPair F n z ∧ StageFieldRead M s z v) at r
  obtain ⟨gm,read⟩ := r.map (by
    intro n nw
    obtain ⟨v,p⟩ := ex _ nw
    refine ⟨v,(hV _).mpr ⟨_,nw,(form _ _).mpr ⟨_,(fm.2 _ nw).2,p⟩⟩,
      ⟨_,(fm.2 _ nw).2,p⟩,?_⟩
    rintro u _ ⟨z,fz,zr⟩
    rw [←map_at fm fz] at zr
    exact stage_field_unique zr p)
  refine ⟨V,G,gm,fun n nw => ?_⟩
  obtain ⟨z,fz,zr⟩ := read _ nw
  rw [←map_at fm fz] at zr
  exact zr

end IU13B1.Large
