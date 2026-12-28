import IU11121RowsCDF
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


theorem large_ray (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (tab : RayTable V i y c f r) (mu : V.mem u i) :
    ∃ t, V.mem t i ∧ LT V.toSets u (V.app ν (V.app r t)) := by
  have spec := interval_full l.1 pr
  obtain ⟨cu,_,lt⟩ := (spec _).mp mu
  obtain ⟨q,mq,no⟩ := (cut_strict cu (pr.2.2.1 _ pr.1.2.1)).mp lt
  obtain ⟨H,base⟩ := ray_base l.1.1
  obtain ⟨d,md,_,hit⟩ := ray_approach l pr tab
    (fun _ m _ => (V.laws.power_spec _ _).mp (pr.1.1 _ (tab.2.1.2 _ m).1))
    ⟨_,mu,lt⟩ (by
      intro z mz
      obtain ⟨w,mw,less⟩ := base_above l base (tab.1.2 _ mz).1
      have wi := base.1 _ mw
      exact ⟨_,wi,((spec _).mp wi).2.2,(tab.2.2 _ wi _).mpr ⟨mz,less⟩⟩) q mq
  exact ⟨_,md,(cut_strict cu (pr.2.2.1 _ (tab.2.1.2 _ md).1)).mpr ⟨q,hit,no⟩⟩

theorem earlier_ray (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (tab : RayTable V i y c f r) (mu : V.mem u i) (mt : V.mem t i)
    (high : LT V.toSets u (V.app ν (V.app r t))) :
    ∃ d, V.mem d i ∧ LT V.toSets d t ∧ LT V.toSets u (V.app ν (V.app r d)) := by
  have cu := interval_cut l.1.1 mu
  obtain ⟨q,mq,no⟩ := (cut_strict cu (pr.2.2.1 _ (tab.2.1.2 _ mt).1)).mp high
  obtain ⟨H,base⟩ := ray_base l.1.1
  obtain ⟨d,md,less⟩ := base_below l.1.1 base mt
  obtain ⟨w,mw,wt,hit⟩ := ray_approach l pr tab
    (fun _ m lt => ray_incl tab m mt lt.1)
    ⟨_,base.1 _ md,less⟩ (by
      intro z mz
      obtain ⟨m,lt⟩ := (tab.2.2 _ mt _).mp mz
      obtain ⟨v,mv,s,h⟩ := base_between l.1.1 base (tab.1.2 _ m).1 mt lt
      have vi := base.1 _ mv
      exact ⟨_,vi,h,(tab.2.2 _ vi _).mpr ⟨m,s⟩⟩) q mq
  exact ⟨_,mw,wt,(cut_strict cu (pr.2.2.1 _ (tab.2.1.2 _ mw).1)).mpr ⟨q,hit,no⟩⟩

def Quantile (V : ZFCModel.{0}) (i r ν u z : V.obj) :=
  ∀ t, V.mem t i → (LT V.toSets z t ↔ ∃ a w, V.atPair r t a ∧ V.atPair ν a w ∧ LT V.toSets u w)

theorem quantile_iff (pr : Probability V.toSets y c ν) (tab : RayTable V i y c f r) :
    Quantile V i r ν u z ↔ ∀ t, V.mem t i →
      (LT V.toSets z t ↔ LT V.toSets u (V.app ν (V.app r t))) := by
  obtain ⟨_,mν⟩ := pr.2.1
  refine forall_congr' fun t => imp_congr_right fun mt => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,w,ta,aw,h⟩
    rw [map_at tab.2.1 ta,map_at mν aw]
    exact h
  exact fun h => ⟨_,_,(tab.2.1.2 _ mt).2,(mν.2 _ (tab.2.1.2 _ mt).1).2,h⟩

theorem quantile_point (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (tab : RayTable V i y c f r) (mu : V.mem u i) :
    ∃ z, V.mem z i ∧ Quantile V i r ν u z := by
  obtain ⟨_,mν⟩ := pr.2.1
  obtain ⟨T,hT⟩ := V.cut i (push r (push ν (V.env u)))
    (fun s => ∃ a w, V.atPair (s 1) (s 0) a ∧ V.atPair (s 2) a w ∧ V.sub w (s 3))
    (by sets16410)
  have read (t) : V.mem t T ↔ V.mem t i ∧ V.sub (V.app ν (V.app r t)) u := by
    refine (hT t).trans (and_congr_right fun mt => ?_)
    constructor
    · rintro ⟨a,w,ta,aw,h⟩
      change V.atPair r t a at ta
      change V.atPair ν a w at aw
      rw [map_at tab.2.1 ta,map_at mν aw]
      exact h
    exact fun h => ⟨_,_,(tab.2.1.2 _ mt).2,(mν.2 _ (tab.2.1.2 _ mt).1).2,h⟩
  let z := V.sUnion T
  have le (t) (mt : V.mem t T) : V.sub t z := fun _ h =>
    (V.laws.union_spec _ _).mpr ⟨_,mt,h⟩
  have upper (t) (mt : V.mem t i) (high : LT V.toSets u (V.app ν (V.app r t))) :
      LT V.toSets z t := by
    obtain ⟨d,md,lt,pos⟩ := earlier_ray l pr tab mu mt high
    apply strict_right _ lt
    intro q mq
    obtain ⟨a,ma,hq⟩ := (V.laws.union_spec _ _).mp mq
    obtain ⟨ai,sm⟩ := (read _).mp ma
    rcases cut_total (interval_cut l.1.1 ai) (interval_cut l.1.1 md) with h|h
    · exact h q hq
    exact (strict_no pos (fun _ h' => sm _ (IU11122.measure_mono pr (tab.2.1.2 _ md).1
      (tab.2.1.2 _ ai).1 (ray_incl tab md ai h) _ h'))).elim
  obtain ⟨t,mt,high⟩ := large_ray l pr tab mu
  have ub := upper t mt high
  obtain ⟨v,mv,sm⟩ := small_ray l pr tab mu
  have lb := le v ((read _).mpr ⟨mv,sm⟩)
  have cz : Cut V.toSets z := by
    obtain ⟨q,hq,no⟩ := (interval_cut l.1.1 mt).1
    refine ⟨⟨_,hq,fun h => no (ub.1 _ h)⟩,?_,?_⟩
    · intro a ma
      obtain ⟨d,md,h⟩ := (V.laws.union_spec _ _).mp ma
      obtain ⟨pa,w,hw,lt⟩ := (interval_cut l.1.1 ((read _).mp md).1).2.1 a h
      exact ⟨pa,_,le d md w hw,lt⟩
    intro a b pa mb lt
    obtain ⟨d,md,h⟩ := (V.laws.union_spec _ _).mp mb
    exact le _ md _ ((interval_cut l.1.1 ((read _).mp md).1).2.2 _ _ pa h lt)
  have ht := interval_full l.1 pr
  refine ⟨z,(ht _).mpr ⟨cz,?_,strict_right ub.1 ((ht _).mp mt).2.2⟩,
    (quantile_iff pr tab).mpr fun d md => ⟨?_,upper _ md⟩⟩
  · intro h
    exact interval_positive l.1.1 mv (V.laws.ext _ _ fun q =>
      iff_of_false (fun m => V.laws.empty_spec _ (h ▸ lb q m)) (V.laws.empty_spec q))
  intro lt
  have no : ¬ V.sub (V.app ν (V.app r d)) u := fun h =>
    strict_no lt (le _ ((read _).mpr ⟨md,h⟩))
  exact ⟨(cut_total (interval_cut l.1.1 mu) (pr.2.2.1 _ (tab.2.1.2 _ md).1)).resolve_right no,
    fun h => no (by rw [h];exact fun _ m => m)⟩

end
end IU11121.Spectra.FreshRows
