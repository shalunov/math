import IUGregoryActualAdmissibleSupportedIndexedTheory

universe paramD

namespace InvariantsUniversality.GregoryFragment

/-- Physical parameter used by the restricted fixed-index theory.
It is exactly (width,(index,(originalParam,used))). -/
def RawRestrictedIndexParam {D : Type paramD} (R : D→D→Prop)
    (width index originalParam used adjusted : D) : Prop :=
  ∃ middle pack,ModelsSetPair R adjusted width middle ∧
    ModelsSetPair R middle index pack ∧ ModelsSetPair R pack originalParam used

theorem actual_restrictedIndexParam_exists {D : Type paramD} (R : D→D→Prop)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (width index originalParam used : D) :
    ∃ adjusted,RawRestrictedIndexParam R width index originalParam used adjusted := by
  obtain ⟨pack,hPack⟩ := pair originalParam used
  obtain ⟨middle,hMiddle⟩ := pair index pack
  obtain ⟨adjusted,hAdjusted⟩ := pair width middle
  exact ⟨adjusted,middle,pack,hAdjusted,hMiddle,hPack⟩

namespace DeltaFormula

def rawRestrictedIndexMiddleF {n : ℕ}
    (index originalParam used middle : Fin n) : DeltaFormula n :=
  bindActualPair middle fun up i pack =>
    (DeltaFormula.equal i (up index)).and (actualPair pack (up originalParam) (up used))

theorem realize_rawRestrictedIndexMiddleF {D : Type paramD} (R : D→D→Prop)
    {n : ℕ} (index originalParam used middle : Fin n) (v : Fin n→D) :
    (rawRestrictedIndexMiddleF index originalParam used middle).realize R v ↔
      ∃ pack,ModelsSetPair R (v middle) (v index) pack ∧ ModelsSetPair R pack (v originalParam) (v used) := by
  unfold rawRestrictedIndexMiddleF
  have read :
      (bindActualPair middle fun up i pack =>
        (DeltaFormula.equal i (up index)).and (actualPair pack (up originalParam) (up used))).realize R v ↔
      ∃ i pack,ModelsSetPair R (v middle) i pack ∧
        i=v index ∧ ModelsSetPair R pack (v originalParam) (v used) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s i t pack
    simp only [DeltaFormula.realize,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨i,pack,h,rfl,hp⟩
    exact ⟨pack,h,hp⟩
  · rintro ⟨pack,h,hp⟩
    exact ⟨v index,pack,h,rfl,hp⟩

def rawRestrictedIndexParamF {n : ℕ} (width index originalParam used adjusted : Fin n) : DeltaFormula n :=
  bindActualPair adjusted fun up w middle =>
    (DeltaFormula.equal w (up width)).and (rawRestrictedIndexMiddleF (up index) (up originalParam) (up used) middle)

theorem realize_rawRestrictedIndexParamF {D : Type paramD} (R : D→D→Prop)
    {n : ℕ} (width index originalParam used adjusted : Fin n) (v : Fin n→D) :
    (rawRestrictedIndexParamF width index originalParam used adjusted).realize R v ↔
      RawRestrictedIndexParam R (v width) (v index) (v originalParam) (v used) (v adjusted) := by
  unfold rawRestrictedIndexParamF
  have read :
      (bindActualPair adjusted fun up w middle =>
        (DeltaFormula.equal w (up width)).and (rawRestrictedIndexMiddleF (up index) (up originalParam) (up used) middle)).realize R v ↔
      ∃ w middle,ModelsSetPair R (v adjusted) w middle ∧ w=v width ∧
        ∃ pack,ModelsSetPair R middle (v index) pack ∧ ModelsSetPair R pack (v originalParam) (v used) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s w t middle
    simp only [DeltaFormula.realize,realize_rawRestrictedIndexMiddleF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨w,middle,h,rfl,pack,hm,hp⟩
    exact ⟨middle,pack,h,hm,hp⟩
  · rintro ⟨middle,pack,h,hm,hp⟩
    exact ⟨v width,middle,h,rfl,pack,hm,hp⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawRestrictedIndexParamF
