import IU11121RowsInc
import IU11121RowsBorelSections
import IU11121RowsPush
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


theorem inc_level (law : Law V i b μ p d ρ)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (mu : V.mem u b) (hit : V.mem r (V.app μ u))
    (le : ∀ x s, V.mem x u → SectionAt V.toSets i a x s → V.mem q (V.app μ s)) :
    ∃ n w, V.mem n V.omega ∧ V.mem w b ∧ V.sub w u ∧ V.mem r (V.app μ w) ∧
      ∀ x s, V.mem x w → SectionAt V.toSets i (V.app f n) x s → V.mem q (V.app μ s) := by
  have pr := law.1.2.1
  obtain ⟨R,hR⟩ := V.relate V.omega b (push f (push i (push μ (push q (V.env u)))))
    (fun z => ∃ e t, V.atPair (z 2) (z 0) e ∧ SectionQuery V (z 3) (z 4) e (z 5) t ∧
      ∀ x, V.mem x (z 1) ↔ V.mem x (z 6) ∧ V.mem x t)
    (by unfold SectionQuery SectionAt;sets16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro n mn
    obtain ⟨t,mt,ht⟩ := section_tests law (mf.2 _ mn).1 q
    obtain ⟨w,mw,hw⟩ := cap_meas pr.1 mu mt
    exact ⟨_,mw,_,_,(mf.2 _ mn).2,ht,hw⟩)
  have read (n) (mn : V.mem n V.omega) :
      V.sub (V.app g n) u ∧ ∀ x s, V.mem x u → SectionAt V.toSets i (V.app f n) x s →
        (V.mem x (V.app g n) ↔ V.mem q (V.app μ s)) := by
    obtain ⟨e,t,h,ht,hw⟩ := ev n mn
    change V.atPair f n e at h
    change SectionQuery V i μ e q t at ht
    rw [← map_at mf h] at ht
    refine ⟨fun x m => ((hw x).mp m).1,?_⟩
    intro x s mx sec
    have xi := event_subset pr.1 mu _ mx
    exact (hw x).trans ((and_iff_right mx).trans
      (query_at pr ht xi (section_measured law (mf.2 _ mn).1 xi sec) sec))
  have ma := law.2.1.2.1.2.2.2 _ _ mf un
  obtain ⟨F,_,val⟩ := sections pr.1 law.2.1 ma
  have gi : Inc V.toSets g := by
    intro n mn x mx
    have xu := (read n mn).1 _ mx
    obtain ⟨k,mk,ik,_,ek⟩ := inc_slice law mf inc un (event_subset pr.1 mu _ xu)
      (val _ (event_subset pr.1 mu _ xu))
    have ms := V.laws.infinity.1.2 _ mn
    exact ((read _ ms).2 _ _ xu (ek _ ms)).mpr (IU11122.measure_mono pr (mk.2 _ mn).1 (mk.2 _ ms).1
      (ik _ mn) _ (((read _ mn).2 _ _ xu (ek _ mn)).mp mx))
  have gu : UnionSeq V.toSets g u := by
    intro x
    refine ⟨?_,fun ⟨_,mn,m⟩ => (read _ mn).1 _ m⟩
    intro mx
    have xi := event_subset pr.1 mu _ mx
    obtain ⟨k,mk,ik,uk,ek⟩ := inc_slice law mf inc un xi (val _ xi)
    obtain ⟨n,mn,m⟩ := (pr.2.2.2.2.2.2 _ _ mk ik uk q).mp (le _ _ mx (val _ xi))
    exact ⟨_,mn,((read _ mn).2 _ _ mx (ek _ mn)).mpr m⟩
  obtain ⟨n,mn,hit'⟩ := (pr.2.2.2.2.2.2 _ _ mg gi gu r).mp hit
  exact ⟨_,_,mn,(mg.2 _ mn).1,(read _ mn).1,hit',fun x s mx sec =>
    ((read _ mn).2 _ _ ((read _ mn).1 _ mx) sec).mp mx⟩

theorem ray_under (l : Leb V.toSets i b μ) (mv : V.mem v b) (hit : V.mem q (V.app μ v)) :
    ∃ t r, V.mem t b ∧ V.mem q (V.app μ t) ∧ V.mem r (V.app μ v) ∧
      ∀ s, V.mem s b → V.mem r (V.app μ s) → V.sub (V.app μ t) (V.app μ s) := by
  have pr := l.2.1
  have cv := pr.2.2.1 _ mv
  obtain ⟨pq,r,mr,lt⟩ := cv.2.1 _ hit
  obtain ⟨α,β,_,hb,rfl⟩ := read_pos (cv.2.1 _ mr).1
  obtain ⟨w,wt⟩ := low_set α β
  have sub (s) (ms : V.mem s b) (m : V.mem (frac α β) (V.app μ s)) : V.sub w (V.app μ s) := by
    intro j mj
    obtain ⟨pos,less⟩ := (wt _).mp mj
    exact (pr.2.2.1 _ ms).2.2 _ _ pos m less
  obtain ⟨t,mt,_,eq⟩ := ray_mass l (weight_cut hb wt) (fun z m =>
    IU11122.measure_mono pr mv pr.1.2.1 (event_subset pr.1 mv) _ (sub _ mv mr z m))
  exact ⟨_,_,mt,eq.symm ▸ (wt _).mpr ⟨pq,lt⟩,mr,by rw [eq];exact sub⟩

end
end IU11121.Spectra.FreshRows
