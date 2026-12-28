import IU13BNativeMSStageFamily

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

inductive StageField where
  | length | words | labels | graph | measure

def StageField.value (s : StageField) {M : ZFCModel.{0}} (i X Y p ν : M.obj) : M.obj :=
  match s with
  | .length => i
  | .words => X
  | .labels => Y
  | .graph => p
  | .measure => ν

def StageFieldRead (M : ZFCModel.{0}) (s : StageField) (z v : M.obj) :=
  ∃ i X Y p ν pν y z', pν = M.ordered p ν ∧ y = M.ordered Y pν ∧
    z' = M.ordered X y ∧ z = M.ordered i z' ∧ v = s.value i X Y p ν

theorem stage_field_unique {s : StageField} {z u v : M.obj}
    (h : StageFieldRead M s z u) (p : StageFieldRead M s z v) : u = v := by
  obtain ⟨i,X,Y,f,N,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨j,A,B,g,M',_,_,_,rfl,rfl,rfl,e,rfl⟩ := p
  obtain ⟨ij,h⟩ := ordered_inj (M := M) e
  obtain ⟨xa,h⟩ := ordered_inj (M := M) h
  obtain ⟨yb,h⟩ := ordered_inj (M := M) h
  obtain ⟨fg,nm⟩ := ordered_inj (M := M) h
  rw [ij,xa,yb,fg,nm]

theorem stage_field_D (s : StageField) :
    M.D (fun q => ∃ z, M.atPair (q 2) (q 1) z ∧ StageFieldRead M s z (q 0)) := by
  cases s <;> unfold StageFieldRead StageField.value <;> sets16410

theorem packed_stage_field {k J Stock F : M.obj} (s : StageField)
    (fm : M.Map F M.omega Stock)
    (pack : ∀ n, M.mem n M.omega → ∃ A B, PackStage M k M.omega J A B (M.app F n)) :
    ∃ V G, M.Map G M.omega V ∧ ∀ n, M.mem n M.omega →
      StageFieldRead M s (M.app F n) (M.app G n) := by
  have ex n (nw : M.mem n M.omega) : ∃ v, StageFieldRead M s (M.app F n) v := by
    obtain ⟨_,_,i,X,Y,p,ν,y,pν,z,_,e₀,e₁,e₂,e₃,_⟩ := pack _ nw
    exact ⟨_,i,X,Y,p,ν,pν,y,z,e₀,e₁,e₂,e₃,rfl⟩
  obtain ⟨φ,sem⟩ := stage_field_D (M := M) s
  let q := M.env F
  have form n v : φ.holds M.mem (push v (push n q)) ↔
      ∃ z, M.atPair F n z ∧ StageFieldRead M s z v := sem _
  obtain ⟨V,hV⟩ := M.laws.replacement φ q M.omega (by
    intro n nw
    obtain ⟨v,p⟩ := ex _ nw
    refine ⟨v,(form _ _).mpr ⟨_,(fm.2 _ nw).2,p⟩,?_⟩
    intro u w
    obtain ⟨z,fz,zr⟩ := (form _ _).mp w
    rw [←map_at fm fz] at zr
    exact stage_field_unique zr p)
  obtain ⟨G,r⟩ := M.relate M.omega V (M.env F)
    (fun q => ∃ z, M.atPair (q 2) (q 0) z ∧ StageFieldRead M s z (q 1))
    (by
      cases s <;> unfold StageFieldRead StageField.value <;> sets16410)
  change M.Rel M.omega V G (fun n v => ∃ z, M.atPair F n z ∧ StageFieldRead M s z v) at r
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

theorem original_stage_field_data {k J A B z : M.obj} (s : StageField)
    (h : PackStage M k M.omega J A B z) :
    ∃ v, StageFieldRead M s z v := by
  obtain ⟨i,X,Y,p,ν,y,pν,z',_,e₀,e₁,e₂,e₃,_⟩ := h
  exact ⟨_,i,X,Y,p,ν,pν,y,z',e₀,e₁,e₂,e₃,rfl⟩

end IU13B1.Large
