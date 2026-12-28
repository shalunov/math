import IU11121RowsUniqueLaw
import IU11122FactorMeasure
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


theorem ray_mass (l : Leb V.toSets i b μ) (ct : Cut V.toSets t) (s : V.sub t (V.app μ i)) :
    ∃ a, V.mem a b ∧ Ray V.toSets i t a ∧ V.app μ a = t := by
  have pr := l.2.1
  have int := interval_full l.1 pr
  by_cases zero : t = V.empty
  · refine ⟨_,sigma_empty pr.1,fun z => iff_of_false (V.laws.empty_spec z)
      (fun h => strict_no h.2 ?_),pr.2.2.2.1.trans zero.symm⟩
    exact fun _ m => (V.laws.empty_spec _ (zero ▸ m)).elim
  by_cases one : t = V.app μ i
  · subst t
    exact ⟨i,pr.1.2.1,fun z => ⟨fun m => ⟨m,((int _).mp m).2.2⟩,And.left⟩,rfl⟩
  have mt := (int _).mpr ⟨ct,zero,s,one⟩
  obtain ⟨a,ha⟩ := ray_at V i t
  exact ⟨a,l.1.2.2.1 _ ⟨_,mt,ha⟩,ha,l.2.2 _ _ mt ha⟩

theorem table_pull (tab : RayTable V i y c f r) (mt : V.mem t i) (ray : Ray V.toSets i t a) :
    Pre V.toSets y f a (V.app r t) := by
  intro z
  refine (tab.2.2 _ mt z).trans (and_congr_right fun m => ?_)
  rw [ray,and_iff_right (tab.1.2 _ m).1]

theorem quantile_ray (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (tab : RayTable V i y c f r) (mg : V.Map g i i)
    (ev : ∀ u, V.mem u i → Quantile V i r ν u (V.app g u))
    (mt : V.mem t i) (ray : Ray V.toSets i t a) :
    ∃ e, V.mem e b ∧ Pre V.toSets i g a e ∧ V.app μ e = V.app ν (V.app r t) := by
  have m := (tab.2.1.2 _ mt).1
  have le := IU11122.measure_mono pr m pr.1.2.1 ((V.laws.power_spec _ _).mp (pr.1.1 _ m))
  rw [same_unit pr.2.2.2.2.1 l.2.1.2.2.2.2.1] at le
  obtain ⟨e,me,he,eq⟩ := ray_mass l (pr.2.2.1 _ m) le
  refine ⟨e,me,fun z => (he z).trans (and_congr_right fun mz => ?_),eq⟩
  rw [ray,and_iff_right (mg.2 _ mz).1,(quantile_iff pr tab).mp (ev _ mz) _ mt]

theorem quantile_law (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (mf : Meas V.toSets y c i b f) (tab : RayTable V i y c f r) (mg : V.Map g i i)
    (ev : ∀ u, V.mem u i → Quantile V i r ν u (V.app g u)) :
    Meas V.toSets i b i b g ∧ ∀ a d, V.mem a b → V.mem d c → Pre V.toSets y f a d →
      ∃ e, V.mem e b ∧ Pre V.toSets i g a e ∧ V.app μ e = V.app ν d := by
  have meas := IU11122.measurable_generated l.1.2 l.2.1.1 mg (by
    rintro a ⟨t,mt,h⟩
    obtain ⟨e,me,pre,_⟩ := quantile_ray l pr tab mg ev mt h
    exact ⟨e,me,pre⟩)
  obtain ⟨η₁,p,h⟩ := IU11122.push_probability l.2.1 l.2.1.1 meas
  obtain ⟨η₂,q,k⟩ := IU11122.push_probability pr l.2.1.1 mf
  have eq := ray_law_unique l.1 p q (by
    intro t a mt ray
    have ma := l.1.2.2.1 _ ⟨_,mt,ray⟩
    obtain ⟨e,me,pre,ee⟩ := quantile_ray l pr tab mg ev mt ray
    exact (h _ _ ma me pre).trans (ee.trans (k _ _ ma (tab.2.1.2 _ mt).1
      (table_pull tab mt ray)).symm))
  refine ⟨meas,?_⟩
  intro a d ma md pre
  obtain ⟨e,me,he⟩ := meas.2 a ma
  exact ⟨e,me,he,(h _ _ ma me he).symm.trans ((eq _ ma).trans (k _ _ ma md pre))⟩

end
end IU11121.Spectra.FreshRows
