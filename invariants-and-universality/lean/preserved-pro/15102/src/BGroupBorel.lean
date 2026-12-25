import BChart
import BGTest
import BTGroupTest
import BHCentral

namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks
open Cardinal InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors
variable {T : Set Law} {n : ℕ}

theorem rows_standard {D : Type} [CommGroup D] [MeasurableSpace D] [StandardBorelSpace D]
    (R : (Fin (n+1) → Labels) → Rows T n D) (hR : Measurable R)
    (hm : Measurable (fun p : D × D => p.1*p.2)) (hi : Measurable (fun x : D => x⁻¹))
    (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥) :
    let H := Host (readers T ℵ₀ (readRows T n D R))
    ∃ _ : MeasurableSpace H, StandardBorelSpace H ∧
      Measurable (fun p : H × H => p.1*p.2) ∧ Measurable (fun x : H => x⁻¹) := by
  let Ω := readers T ℵ₀ (readRows T n D R)
  obtain ⟨e⟩ := label_real
  have ex (m : ℕ) : ∃ w : ℕ → Local T ℵ₀ m, Function.Surjective w := by
    let _ := countable_local T m
    exact exists_surjective_nat _
  choose w hw using ex
  obtain ⟨test,mul,inv⟩ := group_tests Ω e w (lookup_measurable R hR hm hi hBound)
  exact _root_.Blocks.central_borel hm hi (QuotientGroup.mk' (donor Ω).range) (donor Ω)
    (donor_faithful Ω) (donor_central Ω) (QuotientGroup.ker_mk' _)
    (rep Ω e w) (chart Ω e w) (fun _ => rfl) (chart_onto Ω e w hw) test
    (chart_inter Ω e w hw) (chart_recode Ω e w hw) mul inv

theorem kunen_upper (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hk : Kunen ℝ) : BorelHost T n true := by
  obtain ⟨R,hR,hClass,hrecv⟩ := kunen_group_rows T n hk hBound
  let _ : StandardBorelSpace (BorelAbelianDonor T) := borelAbelianDonor_standardBorel T
  obtain ⟨s,std,mul,inv⟩ := rows_standard R hR (borelAbelianDonor_mul T)
    (borelAbelianDonor_inv T) hBound
  let B : BorelGroupHost.{0} := ⟨RowsHost T n R,inferInstance,s,std,mul,inv⟩
  exact ⟨B,fun _ => hClass,hrecv⟩

theorem exact_Borel (hn : 1 ≤ n)
    (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥) :
    (Kunen ℝ ↔ BorelHost T n true) ∧ (Kunen ℝ ↔ BorelHost T n false) :=
  ⟨⟨kunen_upper hBound,fun h => Borel_kunen hn hBound hExact (Borel_external h)⟩,
   ⟨fun h => Borel_external (kunen_upper hBound h),Borel_kunen hn hBound hExact⟩⟩

end InvariantsUniversality.Deletion.EquationalGroups.Blocks
