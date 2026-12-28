import IU13BNativeMSLabelPowerProperties
import IU13BNativeMSIndexedStageFields

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- Mount a coherent actual bank of literal ordinal ultrapower
presentations directly on the original prepared sorted-label pack map.
The local ultrafilter and its full completeness are proved from the
generic finite powers, not put in as replaced stage assumptions. -/
theorem native_packed_stage_ordinal_power_bank {κ J V I Stock F α : M.obj}
    (ko : M.Ordinal κ) (wk : M.mem M.omega κ) (o : M.Ordinal α)
    (jm : M.Map J M.omega V) (fm : M.Map F I Stock)
    (pack : ∀ n, M.mem n I → ∃ A B, PackStage M κ M.omega J A B (M.app F n))
    (power : ∀ i, M.mem i M.omega →
      PowerScope M i κ (M.app J i) ∧ CompleteOn M κ (M.app J i) ∧
      ∃ X, SupportStock M i κ X ∧ PowerFilter M X (M.app J i) ∧
        PowerDecision M X (M.app J i)) :
    ∃ DY DN DH Y N H, M.Map Y I DY ∧ M.Map N I DN ∧ M.Map H I DH ∧
      ∀ i, M.mem i I →
        StageFieldRead M .labels (M.app F i) (M.app Y i) ∧
        StageFieldRead M .measure (M.app F i) (M.app N i) ∧
        PowerFilter M (M.app Y i) (M.app N i) ∧
        PowerDecision M (M.app Y i) (M.app N i) ∧
        CompleteOn M κ (M.app N i) ∧
        (∀ D, M.mem D (M.app N i) → M.sub D (M.app Y i)) ∧
        NativeOrdinalPowerPack M (M.app Y i) (M.app N i) α (M.app H i) := by
  obtain ⟨DY,Y,ym,yr⟩ := packed_stage_field_at .labels fm pack
  obtain ⟨DN,N,nm,nr⟩ := packed_stage_field_at .measure fm pack
  have rows t (ti : M.mem t I) :
      PowerFilter M (M.app Y t) (M.app N t) ∧
      PowerDecision M (M.app Y t) (M.app N t) ∧
      CompleteOn M κ (M.app N t) ∧
      ∀ D, M.mem D (M.app N t) → M.sub D (M.app Y t) := by
    obtain ⟨A,B,i,X,Y',p,ν,y,pν,z,iw,e₀,e₁,e₂,e₃,d⟩ := pack _ ti
    have field (s : StageField) : StageFieldRead M s (M.app F t) (s.value i X Y' p ν) :=
      ⟨i,X,Y',p,ν,pν,y,z,e₀,e₁,e₂,e₃,rfl⟩
    have eqY : M.app Y t = Y' := stage_field_unique (yr _ ti) (field .labels)
    have eqN : M.app N t = ν := stage_field_unique (nr _ ti) (field .measure)
    obtain ⟨sc,co,C,c,fi,de⟩ := power _ iw
    have ex : C = X := M.laws.ext _ _ (fun t => (c t).trans (d.1 t).symm)
    subst C
    obtain ⟨stage,meas⟩ := (label_stage_code_exact iw jm fi sc).mp d
    have sc₀ : ∀ D, M.mem D (M.app J i) → M.sub D X :=
      fun D d' x xd => (stage.words _).mpr (sc _ _ d' xd)
    have sc₁ : ∀ D, M.mem D ν → M.sub D Y' := fun D d' => ((meas D).mp d').1
    rw [eqY,eqN]
    exact ⟨native_power_label_filter stage.labelMap stage.mass fi sc₁,
      native_power_label_decision stage.labelMap stage.mass fi de sc₀,
      native_power_label_complete stage.labelMap stage.mass fi co sc₀ sc₁,sc₁⟩
  obtain ⟨DH,H,hm,hr⟩ := native_ordinal_power_bank ko wk o ym nm rows
  refine ⟨DY,DN,DH,Y,N,H,ym,nm,hm,fun i ii => ?_⟩
  obtain ⟨f,d,c,s⟩ := rows _ ii
  exact ⟨yr _ ii,nr _ ii,f,d,c,s,hr _ ii⟩

end IU13B1.Large
