import IU941PCPCode
import IUMarkedModelClassificationThresholdStock

namespace InvariantsUniversality.MarkedFreeze
open MarkedRank

noncomputable section

/-- §9.4.1(iv), the three equivalent classification conditions. -/
theorem printed_pcpStar_threshold (I : BorelNatIdeal) :
    (markedModelClassifiable I ↔ markedPCPStar I) ∧
    (markedPCPStar I ↔ standardMarkedIdeal I) := by
  have toModels : markedPCPStar I → markedModelClassifiable I := by
    rintro ⟨X,m,s,F,D,h,red,_⟩
    exact ⟨fun _ => 1, (red.trans (pcpStar_to_jOne h)).trans
      (jOne_classifiable_unary.trans unaryIso_to_relIso)⟩
  have fromTypes : standardMarkedIdeal I → markedPCPStar I := by
    have single (h : BorelRed (IdealHead I) MarkedRoster.T.r ∧
        BorelRed MarkedRoster.T.r (IdealHead I)) : markedPCPStar I := by
      refine ⟨coordinate,inferInstance,inferInstance,coordinateER,validPCPStar,
        literal_PCPStar,h.1.trans ?_,BorelRed.trans ?_ h.2⟩
      · refine ⟨packPCP,measurable_packPCP,fun x y => ?_⟩
        change MarkedRoster.T x y ↔ pcpComparison (packPCP x) (packPCP y)
        rw [pcpComparison_exact,unpack_pack,unpack_pack]
      · exact ⟨unpackPCP,measurable_unpackPCP,pcpComparison_exact⟩
    rintro (h|h|h)
    · exact single (idealHead_fin_bireduction I h)
    · exact single (idealHead_finPlusFull_bireduction I h)
    · obtain ⟨r,s⟩ := idealHead_jThree_bireduction I h
      exact ⟨powerCoordinate,inferInstance,inferInstance,powerCoordinateER,validPowerPCP,
        literal_power_PCPStar,r.trans powerPCP_markedPower.2,powerPCP_markedPower.1.trans s⟩
  exact ⟨⟨fun h => fromTypes ((model_classification_threshold I).mp h),toModels⟩,
    ⟨fun h => (model_classification_threshold I).mp (toModels h),fromTypes⟩⟩

end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.printed_pcpStar_threshold
