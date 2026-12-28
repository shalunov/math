import IU11121RowsDynkinCap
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


theorem dynkin_sigma (sig : Sigma V.toSets i b) (dyn : Dynkin V i b d)
    (pair : PairClosed V d d d) : Sigma V.toSets i d := by
  have small (e) (m : V.mem e d) : V.sub e i :=
    (V.laws.power_spec _ _).mp (sig.1 _ (dyn.1 _ m))
  have df (a e t) (ma : V.mem a d) (me : V.mem e d) (h : Diff V.toSets a e t) :
      V.mem t d := by
    obtain ⟨u,hu⟩ := intersection V.laws a e
    exact dyn.2.2.1 _ _ _ ma (pair _ _ _ ma me hu) (fun _ m => ((hu _).mp m).1)
      (fun z => by rw [hu,h];tauto)
  have cup (a e t) (ma : V.mem a d) (me : V.mem e d) (h : UnionOf V.toSets a e t) :
      V.mem t d := by
    obtain ⟨u,hu⟩ := difference V.laws i a
    obtain ⟨v,hv⟩ := difference V.laws u e
    refine df _ _ _ dyn.2.1 (df _ _ _ (df _ _ _ dyn.2.1 ma hu) me hv) ?_
    intro z
    rw [hv,hu,h]
    have := small _ ma z
    have side := small _ me z
    tauto
  refine ⟨fun _ m => sig.1 _ (dyn.1 _ m),dyn.2.1,df,?_⟩
  intro f a mf un
  have mb : V.Map f V.omega b := ⟨mf.1,fun n mn => ⟨dyn.1 _ (mf.2 _ mn).1,(mf.2 _ mn).2⟩⟩
  obtain ⟨g,pref,_⟩ := IU11122.measurable_prefixes sig mb
  have mg : V.Map g V.omega d := by
    refine ⟨pref.1.1,fun n mn => ⟨?_,(pref.1.2 _ mn).2⟩⟩
    have ind := V.induct (push g (V.env d))
      (fun z => ∃ e, V.atPair (z 1) (z 0) e ∧ V.mem e (z 2)) (by sets16410)
    have read (i) (mi : V.mem i V.omega) :
        (∃ e, V.atPair g i e ∧ V.mem e d) ↔ V.mem (V.app g i) d :=
      ⟨fun ⟨_,h,m⟩ => (map_at pref.1 h).symm ▸ m,fun m => ⟨_,(pref.1.2 _ mi).2,m⟩⟩
    apply (read _ mn).mp
    apply ind
    · apply (read _ V.laws.infinity.1.1).mpr
      rw [pref.2.1]
      exact df _ _ _ dyn.2.1 dyn.2.1 (fun z =>
        iff_of_false (V.laws.empty_spec _) (fun h => h.2 h.1))
    · intro i mi ih
      exact (read _ (V.laws.infinity.1.2 _ mi)).mpr
        (cup _ _ _ ((read _ mi).mp ih) (mf.2 _ mi).1 (pref.2.2 _ mi))
    exact mn
  exact dyn.2.2.2 _ _ mg pref.increasing (pref.union mb un)

theorem dynkin_generated {P : V.obj → Prop} (gen : Generated V.toSets i b P)
    (ms : ∀ e, V.mem e s ↔ P e) (pairs : PairClosed V s s s)
    (dyn : Dynkin V i b d) (sd : V.sub s d) : V.sub b d := by
  obtain ⟨T,hT,st,least⟩ := least_dynkin gen.1 (fun _ m => dyn.1 _ (sd _ m))
  have closed := dynkin_pairs gen.1 hT st least (fun _ _ _ m n h => st _ (pairs _ _ _ m n h))
  have bt := gen.2.2 _ (dynkin_sigma gen.1 hT closed) (fun _ h => st _ ((ms _).mpr h))
  exact fun _ m => least d dyn sd _ (bt _ m)

end
end IU11121.Spectra.FreshRows
