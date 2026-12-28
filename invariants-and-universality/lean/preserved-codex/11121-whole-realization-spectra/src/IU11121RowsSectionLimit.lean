import IU11121RowsSectionTests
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


theorem query_at (pr : Probability V.toSets i b μ) (h : SectionQuery V i μ a q s)
    (mx : V.mem x i) (me : V.mem e b) (sec : SectionAt V.toSets i a x e) :
    V.mem x s ↔ V.mem q (V.app μ e) := by
  obtain ⟨_,m⟩ := pr.2.1
  rw [h,and_iff_right mx]
  constructor
  · rintro ⟨t,v,st,ev,k⟩
    rw [← section_eq st sec,map_at m ev]
    exact k
  exact fun k => ⟨_,_,sec,(m.2 _ me).2,k⟩

theorem increasing_tests (law : Law V i b μ p d ρ)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (tests : ∀ n, V.mem n V.omega → SectionTests V i b μ (V.app f n)) :
    SectionTests V i b μ a := by
  have pr := law.1.2.1
  obtain ⟨F,G,_,wt⟩ := weigh law (law.2.1.2.1.2.2.2 _ _ mf un)
  apply (section_tests_iff wt).mpr
  intro q
  obtain ⟨R,hR⟩ := V.relate V.omega b (push f (push i (push μ (V.env q))))
    (fun s => ∃ e, V.atPair (s 2) (s 0) e ∧ SectionQuery V (s 3) (s 4) e (s 5) (s 1))
    (by unfold SectionQuery SectionAt; sets16410)
  obtain ⟨g,mg,read⟩ := select hR (by
    intro n mn
    obtain ⟨e,me,h⟩ := tests n mn q
    exact ⟨_,me,_,(mf.2 _ mn).2,h⟩)
  have ev (n) (mn : V.mem n V.omega) : SectionQuery V i μ (V.app f n) q (V.app g n) := by
    obtain ⟨e,h,k⟩ := read n mn
    change V.atPair f n e at h
    rw [map_at mf h]
    exact k
  obtain ⟨s,ms,us⟩ := union_event pr.1 mg
  refine ⟨s,ms,?_⟩
  intro x
  by_cases mx : V.mem x i
  case neg =>
    exact iff_of_false (fun m => mx ((V.laws.power_spec _ _).mp (pr.1.1 _ ms) _ m))
      (fun h => mx h.1)
  obtain ⟨sec,eq,_⟩ := wt.2.2.2.2.1 x mx
  obtain ⟨h,mh,val⟩ := slice_map pr.1 law.2.1 mx
  obtain ⟨k,mk,hk⟩ := gather mh.1 mf (fun n mn => mh.2 _ (mf.2 _ mn).1)
  have ik : Inc V.toSets k := by
    intro n mn z mz
    obtain ⟨m,t⟩ := (hk _ mn z).mp mz
    exact (hk _ (V.laws.infinity.1.2 _ mn) z).mpr ⟨m,inc n mn _ t⟩
  have uk : UnionSeq V.toSets k (V.app F x) := by
    intro z
    rw [sec,un]
    constructor
    · rintro ⟨mz,n,mn,hit⟩
      exact ⟨_,mn,(hk _ mn _).mpr ⟨mz,by rw [val _ mz];exact hit⟩⟩
    rintro ⟨n,mn,hit⟩
    obtain ⟨mz,t⟩ := (hk _ mn _).mp hit
    rw [val _ mz] at t
    exact ⟨mz,n,mn,t⟩
  rw [us,and_iff_right mx,eq,pr.2.2.2.2.2.2 _ _ mk ik uk]
  refine exists_congr fun n => and_congr_right fun mn =>
    query_at pr (ev n mn) mx (mk.2 _ mn).1 ?_
  intro z
  exact (hk n mn z).trans (and_congr_right fun mz => by rw [val _ mz])

end
end IU11121.Spectra.FreshRows
