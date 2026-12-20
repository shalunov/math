module
public import SKNativeR102BoxCheck

@[expose] public section
namespace SKCold.R102Threshold

set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

theorem r102_box_01 : boxCheck ⟨cut 55516500000000000000000,cut 55581812500000000000000⟩=true := by
  decide +kernel

theorem r102_box_02 : boxCheck ⟨cut 55581812500000000000000,cut 55647125000000000000000⟩=true := by
  decide +kernel

theorem r102_box_03 : boxCheck ⟨cut 55647125000000000000000,cut 55663453125000000000000⟩=true := by
  decide +kernel

theorem r102_box_04 : boxCheck ⟨cut 55663453125000000000000,cut 55667535156250000000000⟩=true := by
  decide +kernel

theorem r102_box_05 : boxCheck ⟨cut 55667535156250000000000,cut 55669576171875000000000⟩=true := by
  decide +kernel

theorem r102_box_06 : boxCheck ⟨cut 55669576171875000000000,cut 55669831298828125000000⟩=true := by
  decide +kernel

theorem r102_box_07 : boxCheck ⟨cut 55669831298828125000000,cut 55669958862304687500000⟩=true := by
  decide +kernel

theorem r102_box_08 : boxCheck ⟨cut 55669958862304687500000,cut 55670086425781250000000⟩=true := by
  decide +kernel

theorem r102_box_09 : boxCheck ⟨cut 55670086425781250000000,cut 55670213989257812500000⟩=true := by
  decide +kernel

theorem r102_box_10 : boxCheck ⟨cut 55670213989257812500000,cut 55670341552734375000000⟩=true := by
  decide +kernel

theorem r102_box_11 : boxCheck ⟨cut 55670341552734375000000,cut 55670596679687500000000⟩=true := by
  decide +kernel

theorem r102_box_12 : boxCheck ⟨cut 55670596679687500000000,cut 55670851806640625000000⟩=true := by
  decide +kernel

theorem r102_box_13 : boxCheck ⟨cut 55670851806640625000000,cut 55671106933593750000000⟩=true := by
  decide +kernel

theorem r102_box_14 : boxCheck ⟨cut 55671106933593750000000,cut 55671617187500000000000⟩=true := by
  decide +kernel

theorem r102_box_15 : boxCheck ⟨cut 55671617187500000000000,cut 55672127441406250000000⟩=true := by
  decide +kernel

theorem r102_box_16 : boxCheck ⟨cut 55672127441406250000000,cut 55672637695312500000000⟩=true := by
  decide +kernel

theorem r102_box_17 : boxCheck ⟨cut 55672637695312500000000,cut 55673658203125000000000⟩=true := by
  decide +kernel

theorem r102_box_18 : boxCheck ⟨cut 55673658203125000000000,cut 55674678710937500000000⟩=true := by
  decide +kernel

theorem r102_box_19 : boxCheck ⟨cut 55674678710937500000000,cut 55675699218750000000000⟩=true := by
  decide +kernel

theorem r102_box_20 : boxCheck ⟨cut 55675699218750000000000,cut 55677740234375000000000⟩=true := by
  decide +kernel

theorem r102_box_21 : boxCheck ⟨cut 55677740234375000000000,cut 55679781250000000000000⟩=true := by
  decide +kernel

theorem r102_box_22 : boxCheck ⟨cut 55679781250000000000000,cut 55683863281250000000000⟩=true := by
  decide +kernel

theorem r102_box_23 : boxCheck ⟨cut 55683863281250000000000,cut 55687945312500000000000⟩=true := by
  decide +kernel

theorem r102_box_24 : boxCheck ⟨cut 55687945312500000000000,cut 55696109375000000000000⟩=true := by
  decide +kernel

theorem r102_box_25 : boxCheck ⟨cut 55696109375000000000000,cut 55704273437500000000000⟩=true := by
  decide +kernel

theorem r102_box_26 : boxCheck ⟨cut 55704273437500000000000,cut 55712437500000000000000⟩=true := by
  decide +kernel

theorem r102_box_27 : boxCheck ⟨cut 55712437500000000000000,cut 55728765625000000000000⟩=true := by
  decide +kernel

theorem r102_box_28 : boxCheck ⟨cut 55728765625000000000000,cut 55745093750000000000000⟩=true := by
  decide +kernel

theorem r102_box_29 : boxCheck ⟨cut 55745093750000000000000,cut 55777750000000000000000⟩=true := by
  decide +kernel

theorem r102_box_30 : boxCheck ⟨cut 55777750000000000000000,cut 55810406250000000000000⟩=true := by
  decide +kernel

theorem r102_box_31 : boxCheck ⟨cut 55810406250000000000000,cut 55843062500000000000000⟩=true := by
  decide +kernel

theorem r102_box_32 : boxCheck ⟨cut 55843062500000000000000,cut 55908375000000000000000⟩=true := by
  decide +kernel

theorem r102_box_33 : boxCheck ⟨cut 55908375000000000000000,cut 56039000000000000000000⟩=true := by
  decide +kernel

theorem r102_exact_cell_check : boxRun 5.55165 5.60390 r102InteriorCuts=true := by
  have h₀ : (5.55165:ℚ)=cut 55516500000000000000000 := by norm_num [cut]
  have h₁ : (5.60390:ℚ)=cut 56039000000000000000000 := by norm_num [cut]
  rw [h₀,h₁]
  simp only [r102InteriorCuts,boxRun,
    r102_box_01, r102_box_02, r102_box_03, r102_box_04, r102_box_05,
    r102_box_06, r102_box_07, r102_box_08, r102_box_09, r102_box_10,
    r102_box_11, r102_box_12, r102_box_13, r102_box_14, r102_box_15,
    r102_box_16, r102_box_17, r102_box_18, r102_box_19, r102_box_20,
    r102_box_21, r102_box_22, r102_box_23, r102_box_24, r102_box_25,
    r102_box_26, r102_box_27, r102_box_28, r102_box_29, r102_box_30,
    r102_box_31, r102_box_32, r102_box_33,
    Bool.true_and]

end SKCold.R102Threshold
end
#print axioms SKCold.R102Threshold.r102_exact_cell_check
