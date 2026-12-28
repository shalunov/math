import IU11121RowsGapZero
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


theorem sorted_excess (law : Law V i b μ p d ρ) (be : BaseField V b i e)
    (se : Sigma V.toSets p e) (ed : V.sub e d)
    (ma : V.mem a d) (mt : V.mem t d) (sa : LowerSide V i a) (st : LowerSide V i t)
    (le : StripLE V e ρ a ρ t) : V.app ρ (omitE V a t) = V.empty := by
  obtain ⟨l,rl⟩ := V.relate i i (V.env i) (fun s => V.sub (s 0) (s 1)) (by sets16410)
  have tot : FullOrder V i l := by
    intro y w my mw
    rcases cut_total (interval_cut law.1.1.1 my) (interval_cut law.1.1.1 mw) with h|h
    · exact .inl ((rl.2 _ _ my mw).mpr h)
    exact .inr ((rl.2 _ _ mw my).mpr h)
  have pr := law.2.2.1
  have mj := inJ (sigma_field pr.1) ma mt
  have h := strip_join law pr be se ed tot mt ma mt
    (fun x y w mx my mw k => sa x y w mx my mw ((rl.2 _ _ my mw).mp k))
    (fun x y w mx my mw k => st x y w mx my mw ((rl.2 _ _ my mw).mp k)) le
    (fun _ _ => le_rfl) _ se.2.1
  have all (z) (mz : V.mem z d) : meetE V p z = z := V.laws.ext _ _ fun x =>
    (onM _ _ _ _).trans (and_iff_right_of_imp (event_subset pr.1 mz x))
  rw [all _ mj,all _ mt] at h
  have sub : V.sub t (joinE V a t) := fun _ k => (onJ _ _ _ _).mpr (.inr k)
  have eq := le_antisymm h (charge_le (sigma_field pr.1) (probability_charge pr) mj mt sub)
  have v := congrArg Amount.val eq
  rw [qty_val (probability_charge pr).1 mj,qty_val (probability_charge pr).1 mt] at v
  apply quiet_step pr mt mj sub v.symm
  intro x
  rw [onO,onJ]
  tauto

def StripMatch (V : ZFCModel.{0}) (e ρ a ν t : V.obj) :=
  ∀ u, V.mem u e → qty V ρ (meetE V u a) = qty V ν (meetE V u t)

theorem match_total (pr : Probability V.toSets p d ρ) (pn : Probability V.toSets p d ν)
    (se : Sigma V.toSets p e) (ma : V.mem a d) (mt : V.mem t d)
    (h : StripMatch V e ρ a ν t) : V.app ρ a = V.app ν t := by
  have v := congrArg Amount.val (h _ se.2.1)
  have all (z) (mz : V.mem z d) : meetE V p z = z := V.laws.ext _ _ fun x =>
    (onM _ _ _ _).trans (and_iff_right_of_imp (event_subset pr.1 mz x))
  rwa [all _ ma,all _ mt,qty_val (probability_charge pr).1 ma,
    qty_val (probability_charge pn).1 mt] at v

theorem match_complement (pr : Probability V.toSets p d ρ) (pn : Probability V.toSets p d ν)
    (ed : V.sub e d) (base : SameBase V e ρ ν) (ma : V.mem a d) (mt : V.mem t d)
    (h : StripMatch V e ρ a ν t) :
    StripMatch V e ρ (omitE V p a) ν (omitE V p t) := by
  intro u mu
  have al := sigma_field pr.1
  apply add_left_cancel (a := qty V ρ (meetE V u a))
  rw [strip_complement al (probability_charge pr) (ed _ mu) ma,h _ mu,
    strip_complement al (probability_charge pn) (ed _ mu) mt,base _ mu]

theorem match_excess (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (ma : V.mem a d) (mt : V.mem t d) (sa : LowerSide V i a) (st : LowerSide V i t)
    (mx : V.mem x d) (my : V.mem y d) (ha : StripMatch V e ρ a ν x)
    (ht : StripMatch V e ρ t ν y) (sub : V.sub x y) : V.app ρ (omitE V a t) = V.empty := by
  apply sorted_excess law be se ed ma mt sa st
  intro u mu
  rw [ha _ mu,ht _ mu]
  have al := sigma_field pr.1
  exact charge_le al (probability_charge pr) (inM al (ed _ mu) my) (inM al (ed _ mu) mx)
    fun _ m => (onM _ _ _ _).mpr ⟨((onM _ _ _ _).mp m).1,sub _ ((onM _ _ _ _).mp m).2⟩

end
end IU11121.Spectra.FreshRows
