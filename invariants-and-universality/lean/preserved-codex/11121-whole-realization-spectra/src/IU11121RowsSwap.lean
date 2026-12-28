import IU11121RowsReplace
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem swap_sum {f g x h k : Amount V} (fx : f+h=x+g) (gx : g+k=x+f) : h+k=x+x := by
  apply add_left_cancel (a := f+g)
  calc
    _ = f+h+(g+k) := by ac_rfl
    _ = x+g+(x+f) := by rw [fx,gx]
    _ = _ := by ac_rfl

theorem swap_same {f g x h : Amount V} (fx : f+h=x+g) (gx : g+h=x+f) : f=g := by
  rcases lt_trichotomy f g with l|l|l
  · have k := add_lt_add_left l h
    rw [fx,gx] at k
    exact (add_lt_add_right l x).not_gt k |>.elim
  · exact l
  have k := add_lt_add_left l h
  rw [fx,gx] at k
  exact (add_lt_add_right l x).not_gt k |>.elim

theorem extreme_swap (ex : Extreme V.toSets d (Graph V.toSets i b i p d μ F) ν)
    (se : Sigma V.toSets p e) (be : BaseField V b i e) (ed : V.sub e d)
    (cf : ChargeE V d f) (cg : ChargeE V d g) (lf : BelowE V d f ν) (lg : BelowE V d g ν)
    (same : ∀ u, V.mem u e → qty V f u = qty V g u) :
    ∀ u, V.mem u d → qty V f u = qty V g u := by
  obtain ⟨h,gh,eh⟩ := replace_graph ex.1 se be ed cf cg lf lg same
  obtain ⟨k,gk,ek⟩ := replace_graph ex.1 se be ed cg cf lg lf fun _ m => (same _ m).symm
  have eq := ex.2 h k gh gk (by
    intro a ma
    have l := (probability_charge gh.1).1
    have r := (probability_charge gk.1).1
    have n := (probability_charge ex.1.1).1
    rw [← qty_val l ma,← qty_val r ma,← qty_val n ma]
    have e := swap_sum (eh _ ma) (ek _ ma)
    exact ⟨_,amount_sum _ _,(amount_read _ _ _).mpr e.symm⟩)
  subst k
  exact fun _ m => swap_same (eh _ m) (ek _ m)

theorem project_minor (ex : Extreme V.toSets d (Graph V.toSets i b i p d μ F) ν)
    (se : Sigma V.toSets p e) (be : BaseField V b i e) (ed : V.sub e d)
    (ma : V.mem a d) (mt : V.mem t d) (dis : Disjoint V.toSets a t)
    (ch : ChargeE V e h)
    (l : ∀ u, V.mem u e → qty V h u ≤ qty V ν (meetE V u a))
    (r : ∀ u, V.mem u e → qty V h u ≤ qty V ν (meetE V u t)) :
    qty V h p = 0 := by
  have al := sigma_field ex.1.1.1
  have cn := probability_charge ex.1.1
  have lift (s) (ms : V.mem s d) (le : ∀ u, V.mem u e → qty V h u ≤ qty V ν (meetE V u s)) :
      ∃ f, ChargeE V d f ∧ BelowE V d f ν ∧
        (∀ u, V.mem u d → qty V f u ≤ qty V ν (meetE V u s)) ∧
        ∀ u, V.mem u e → qty V f u = qty V h u := by
    obtain ⟨j,cj,rj⟩ := charge_on al al (fun _ m => m) cn ms
    obtain ⟨f,cf,lf,ef⟩ := dominated_extension (sigma_field se) al ed cj ch
      fun u mu => (le _ mu).trans_eq (rj u (ed _ mu)).symm
    have small (u) (mu : V.mem u d) := (lf u mu).trans_eq (rj u mu)
    exact ⟨f,cf,fun u mu => (small u mu).trans (charge_le al cn mu (inM al mu ms)
      fun _ m => ((onM _ _ _ _).mp m).1),small,ef⟩
  obtain ⟨f,cf,lf,sf,ef⟩ := lift _ ma l
  obtain ⟨g,cg,lg,sg,eg⟩ := lift _ mt r
  have eq := extreme_swap ex se be ed cf cg lf lg fun _ mu => (ef _ mu).trans (eg _ mu).symm
  have empty1 : meetE V a t = V.empty := V.laws.ext _ _ fun z =>
    (onM _ _ _ _).trans (iff_of_false (fun m => dis _ m.1 m.2) (V.laws.empty_spec _))
  have empty2 : meetE V (omitE V p a) a = V.empty := V.laws.ext _ _ fun z =>
    (onM _ _ _ _).trans (iff_of_false (fun m => ((onO _ _ _ _).mp m.1).2 m.2) (V.laws.empty_spec _))
  have k := sg _ ma
  have j := sf _ (inO al al.2.1 ma)
  rw [empty1,charge_zero al cn] at k
  rw [empty2,charge_zero al cn] at j
  rw [← ef _ se.2.1,← charge_part al cf al.2.1 ma (field_sub al ma),eq _ ma,
    le_antisymm k (amount_nonneg _),le_antisymm j (amount_nonneg _),add_zero]

end
end IU11121.Spectra.FreshRows
