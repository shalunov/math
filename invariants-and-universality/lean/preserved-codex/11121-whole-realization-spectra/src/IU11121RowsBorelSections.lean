import IU11121RowsSectionLimit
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


theorem rectangle_inter (first : ProdSet V.toSets a b e) (second : ProdSet V.toSets c d f)
    (ca : Intersection V.toSets a c u) (cb : Intersection V.toSets b d v)
    (pair : Intersection V.toSets e f t) : ProdSet V.toSets u v t := by
  intro z
  rw [pair]
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨x,y,mx,my,rfl⟩ := (first _).mp m
    obtain ⟨nx,ny⟩ := (prod_mem second).mp n
    exact ⟨_,_,(ca _).mpr ⟨mx,nx⟩,(cb _).mpr ⟨my,ny⟩,rfl⟩
  rintro ⟨x,y,mx,my,rfl⟩
  obtain ⟨h,k⟩ := (ca _).mp mx
  obtain ⟨l,n⟩ := (cb _).mp my
  exact ⟨(prod_mem first).mpr ⟨h,l⟩,(prod_mem second).mpr ⟨k,n⟩⟩

theorem section_tests (law : Law V i b μ p d ρ) (ma : V.mem a d) :
    SectionTests V i b μ a := by
  have sig := law.1.2.1.1
  have alg := law.2.1.2
  obtain ⟨s,hs⟩ := V.cut d (V.env b) (fun z =>
    ∃ u v, V.mem u (z 1) ∧ V.mem v (z 1) ∧ ProdSet V.toSets u v (z 0)) (by unfold ProdSet;sets16410)
  have ms (e) : V.mem e s ↔ ∃ u v, V.mem u b ∧ V.mem v b ∧ ProdSet V.toSets u v e :=
    (hs _).trans ⟨And.right,fun h => ⟨alg.2.1 _ h,h⟩⟩
  have pairs : PairClosed V s s s := by
    intro e f t me mf cap
    obtain ⟨u,v,mu,mv,pr⟩ := (ms _).mp me
    obtain ⟨w,z,mw,mz,pr'⟩ := (ms _).mp mf
    obtain ⟨U,mU,hU⟩ := cap_meas sig mu mw
    obtain ⟨L,mL,hL⟩ := cap_meas sig mv mz
    exact (ms _).mpr ⟨U,L,mU,mL,rectangle_inter pr pr' hU hL cap⟩
  obtain ⟨B,hB⟩ := V.cut d (push i (push b (V.env μ)))
    (fun z => SectionTests V (z 1) (z 2) (z 3) (z 0))
    (by unfold SectionTests SectionQuery SectionAt;sets16410)
  have read (e) : V.mem e B ↔ V.mem e d ∧ SectionTests V i b μ e := hB _
  have sub : V.sub s B := by
    intro e me
    obtain ⟨_,_,mu,mv,pr⟩ := (ms _).mp me
    exact (read _).mpr ⟨((hs _).mp me).1,rectangle_tests law mu mv pr⟩
  have dyn : Dynkin V p d B := by
    refine ⟨fun _ m => ((read _).mp m).1,sub _ ((ms _).mpr ⟨_,_,sig.2.1,sig.2.1,law.2.1.1⟩),
      ?_,?_⟩
    · intro e t u me mt h dif
      obtain ⟨em,te⟩ := (read _).mp me
      obtain ⟨tm,tt⟩ := (read _).mp mt
      exact (read _).mpr ⟨alg.1.2.2.1 _ _ _ em tm dif,difference_tests law em tm h dif te tt⟩
    intro f e mf inc un
    have m : V.Map f V.omega d :=
      ⟨mf.1,fun n mn => ⟨((read _).mp (mf.2 _ mn).1).1,(mf.2 _ mn).2⟩⟩
    exact (read _).mpr ⟨alg.1.2.2.2 _ _ m un,increasing_tests law m inc un
      (fun _ h => ((read _).mp (mf.2 _ h).1).2)⟩
  exact ((read _).mp (dynkin_generated alg ms pairs dyn sub _ ma)).2

theorem positive_sections (law : Law V i b μ p d ρ) (ma : V.mem a d) :
    ∃ e, V.mem e b ∧ ∀ x, V.mem x e ↔ V.mem x i ∧ ¬ NullSection V i μ a x := by
  obtain ⟨f,g,w,wt⟩ := weigh law ma
  obtain ⟨_,mg⟩ := wt.2.2.2.1
  have tests := (section_tests_iff wt).mp (section_tests law ma)
  obtain ⟨Q,h,hq,mh,oh⟩ := IU11122.ratio_codes V
  obtain ⟨r,hr⟩ := V.relate V.omega b (push h (push g (V.env i)))
    (fun z => ∃ q, V.atPair (z 2) (z 0) q ∧ ∀ x, V.mem x (z 1) ↔
      V.mem x (z 4) ∧ ∃ v, V.atPair (z 3) x v ∧ V.mem q v) (by sets16410)
  obtain ⟨F,mF,ev⟩ := select hr (by
    intro n mn
    obtain ⟨s,ms,rs⟩ := tests (V.app h n)
    refine ⟨s,ms,_,(mh.2 _ mn).2,fun x => (rs _).trans (and_congr_right fun m => ?_)⟩
    exact ⟨fun k => ⟨_,(mg.2 _ m).2,k⟩,fun ⟨_,e,k⟩ => (map_at mg e).symm ▸ k⟩)
  obtain ⟨e,me,un⟩ := union_event law.1.2.1.1 mF
  refine ⟨_,me,?_⟩
  intro x
  rw [un]
  constructor
  · rintro ⟨n,mn,hit⟩
    obtain ⟨q,_,rd⟩ := ev n mn
    obtain ⟨mx,v,hv,k⟩ := (rd _).mp hit
    change V.atPair g x v at hv
    refine ⟨mx,fun no => ?_⟩
    rw [← map_at mg hv,(section_null wt mx).mp no] at k
    exact V.laws.empty_spec _ k
  rintro ⟨mx,no⟩
  have cg := (wt.2.2.2.2.1 x mx).2.2
  obtain ⟨_,_,hit⟩ := threshold_inside cg (fun z => no ((section_null wt mx).mpr z))
  obtain ⟨n,mn,hv⟩ := oh _ ((hq _).mpr (cg.2.1 _ hit).1)
  obtain ⟨q,e,rd⟩ := ev n mn
  change V.atPair h n q at e
  rw [← hv,map_at mh e] at hit
  exact ⟨_,mn,(rd _).mpr ⟨mx,_,(mg.2 _ mx).2,hit⟩⟩

end
end IU11121.Spectra.FreshRows
