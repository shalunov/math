import IU11121RowsNormalizeMass
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem diffuse_value (lb : Leb V.toSets i b μ) (pr : Probability V.toSets i b ν)
    (na : Atomless V.toSets i ν) (ct : Cut V.toSets t)
    (le : V.sub t (V.app μ i)) : ∃ a, V.mem a b ∧ V.app ν a = t := by
  obtain ⟨s,ms,eq⟩ := lebesgue_value lb ct le
  obtain ⟨g,h,tr,mh,inv⟩ := inverse_law lb pr na
  obtain ⟨a,ma,pre⟩ := mh.2 s ms
  obtain ⟨w,mw,read,val⟩ := tr.2 a ma
  have e : w = s := by
    apply V.laws.ext
    intro x
    rw [read,pre]
    by_cases mx : V.mem x i
    · rw [and_iff_right mx,and_iff_right (tr.1.1.2 _ mx).1,inv _ mx]
    exact iff_of_false (fun h => mx h.1) (fun h => mx (event_subset pr.1 ms x h))
  exact ⟨_,ma,val.symm.trans (e ▸ eq)⟩

theorem slice_value (law : Law V i b μ p d ρ) (mr : V.mem r b)
    (z : Amount V) (le : z ≤ qty V μ r) :
    ∃ a, V.mem a b ∧ V.sub a r ∧ qty V μ a = z := by
  have pr := law.1.2.1
  have mm := (probability_charge pr).1
  by_cases zero : V.app μ r = V.empty
  · have h := (qty_zero mm mr).mpr zero
    exact ⟨_,mr,fun _ m => m,le_antisymm (h.symm ▸ amount_nonneg z) le⟩
  have cm := pr.2.2.1 _ mr
  have zm : V.sub z.val (V.app μ r) := by
    rw [← qty_val mm mr]
    exact le
  obtain ⟨u,du⟩ := IU11122.division_set (V := V) (V.app μ r) z.val
  obtain ⟨o,dd⟩ := IU11122.division_set (V := V) (V.app μ r) (V.app μ r)
  have uo := (division_le (x := z) (y := ⟨_,cm⟩) cm zm (fun _ m => m) du dd).1
  rw [same_unit (IU11122.division_unit cm zero dd) pr.2.2.2.2.1] at uo
  obtain ⟨ν,cond⟩ := condition_probability pr mr zero
  obtain ⟨s,ms,eq⟩ := diffuse_value law.1 cond.1
    (conditioned_atomless law.1.1 pr (law_atomless law) cond) (IU11122.division_cut z.cut zm du) uo
  obtain ⟨a,ma,cap⟩ := cap_meas pr.1 ms mr
  have sub : V.sub a r := fun _ m => ((cap _).mp m).2
  have da := (cond.2 _ _ ms cap).1
  rw [eq] at da
  refine ⟨_,ma,sub,amount_eq ?_⟩
  rw [qty_val mm ma]
  exact division_cancel cm (pr.2.2.1 _ ma) z.cut (IU11122.measure_mono pr ma mr sub) zm da du

end
end IU11121.Spectra.FreshRows
