import IU11121RowsAmbientRefinement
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

theorem free_volume (sp : Space V K Y) (fin : FiniteSet V K)
    (sub : V.sub D Y) (uk : V.sub U K) (diff : Diff V.toSets K U I)
    (ctl : Controls V Y D U) (ma : V.Map a I V.two)
    (read : ∀ w, V.mem w E ↔ V.mem w D ∧ V.sub a w) :
    number V E * internalExp 2 (number V I) = number V D := by
  obtain ⟨A,ta⟩ := tabulate V U D
  obtain ⟨F,extra⟩ := V.map_space I V.two
  have ik : V.sub I K := fun _ m => ((diff _).mp m).1
  have count := refine_count sp sub uk ⟨fun _ m => m,fin⟩ diff ctl ta (whole_table sp sub) extra
  have es : V.sub E Y := fun _ m => sub _ ((read _).mp m).1
  have fe := fin_sub (finite_space fin sp) es
  have fa := table_small (fin_sub fin uk) ta
  have le : V.AtMost E A := by
    obtain ⟨r,hr⟩ := V.relate E A (V.env K) (fun z => V.sub (z 1) (z 0)) (by sets16410)
    apply disjoint_codes hr
    · intro w mw
      obtain ⟨v,mv,s⟩ := restricted ((sp _).mp (es _ mw)) uk
      exact ⟨_,(ta _).mpr ⟨mv,w,((read _).mp mw).1,s⟩,s⟩
    intro x y u mx my mu ux uy
    have xm := (sp _).mp (es _ mx)
    have ym := (sp _).mp (es _ my)
    apply V.map_ext xm ym
    intro i mi
    by_cases h : V.mem i U
    · have t := ((((ta _).mp mu).1).2 _ h).2
      exact (map_at xm (ux _ t)).trans (map_at ym (uy _ t)).symm
    have t := (ma.2 _ ((diff _).mpr ⟨mi,h⟩)).2
    exact (map_at xm (((read _).mp mx).2 _ t)).trans (map_at ym (((read _).mp my).2 _ t)).symm
  have ge : V.AtMost A E := by
    obtain ⟨r,hr⟩ := V.relate A E (V.env K) (fun z => V.sub (z 0) (z 1)) (by sets16410)
    apply disjoint_codes hr
    · intro v mv
      have vm := ((ta _).mp mv).1
      obtain ⟨w,mw,vw,aw⟩ := ProductSpace.merge uk diff vm ma
      have wd := (evaluates sp sub uk ctl ta ((sp _).mpr mw) vm vw).mp mv
      exact ⟨_,(read _).mpr ⟨wd,aw⟩,vw⟩
    intro x y w mx my mw xw yw
    exact sub_unique ((ta _).mp mx).1 ((ta _).mp my).1 ((sp _).mp (es _ mw)) xw yw
  rw [(number_eq fe fa).mp (antisymm le ge),← word_count (fin_sub fin ik) extra,count]

theorem mask_volume (sp : Space V m F) (fin : FiniteSet V m)
    (sub : V.sub U m) (mg : V.Map g U V.two) (diff : Diff V.toSets m U I) :
    number V F = internalExp 2 (number V g) * internalExp 2 (number V I) := by
  obtain ⟨A,a⟩ := V.map_space U V.two
  obtain ⟨D,d⟩ := V.map_space I V.two
  have fu := fin_sub fin sub
  have fi := fin_sub fin (show V.sub I m from fun _ m => ((diff _).mp m).1)
  have count := refine_count sp (fun _ m => m) sub ⟨fun _ m => m,fin⟩ diff
    (controls_space V F U) (full_table sp sub a) (whole_table sp (fun _ m => m)) d
  rw [count,word_count fu a,word_count fi d,(size_of_map mg fu).2]

end
end IU11121.Spectra.FreshRows
