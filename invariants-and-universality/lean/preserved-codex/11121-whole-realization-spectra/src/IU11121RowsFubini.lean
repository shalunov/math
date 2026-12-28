import IU11121RowsRectangle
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


theorem null_to_slices (law : Law V i b μ p d ρ) (ma : V.mem a d)
    (zero : V.app ρ a = V.empty) : AE V.toSets i b μ (NullSection V i μ a) := by
  obtain ⟨Q,h,hq,mh,oh⟩ := IU11122.ratio_codes V
  obtain ⟨r,hr⟩ := V.relate V.omega b (push h (push a (push i (V.env μ))))
    (fun z => ∃ q, V.atPair (z 2) (z 0) q ∧ SectionQuery V (z 4) (z 5) (z 3) q (z 1))
    (by unfold SectionQuery SectionAt;sets16410)
  obtain ⟨f,mf,ev⟩ := select hr (by
    intro n mn
    obtain ⟨s,ms,rs⟩ := section_tests law ma (V.app h n)
    exact ⟨_,ms,_,(mh.2 _ mn).2,rs⟩)
  have query (n) (mn : V.mem n V.omega) : SectionQuery V i μ a (V.app h n) (V.app f n) := by
    obtain ⟨q,eq,qu⟩ := ev n mn
    change V.atPair h n q at eq
    rw [map_at mh eq]
    exact qu
  have pr := law.1.2.1
  obtain ⟨e,me,un⟩ := union_event pr.1 mf
  refine ⟨e,me,(null_sequence pr mf (fun _ m => null_query law ma zero (mf.2 _ m).1
    (query _ m)) un).2,?_⟩
  intro x mx no
  obtain ⟨F,mF,val⟩ := sections pr.1 law.2.1 ma
  refine ⟨_,val x mx,empty_bound (V := V) ?_⟩
  intro q mq
  obtain ⟨n,mn,eq⟩ := oh _ ((hq _).mpr (((pr.2.2.1 _ (mF.2 _ mx).1).2.1 _ mq).1))
  rw [← eq] at mq
  exact (no ((un _).mpr ⟨_,mn,(query_at pr (query _ mn) mx (mF.2 _ mx).1 (val _ mx)).mpr mq⟩)).elim

theorem slices_to_null (law : Law V i b μ p d ρ) (ma : V.mem a d)
    (ae : AE V.toSets i b μ (NullSection V i μ a)) : V.app ρ a = V.empty := by
  obtain ⟨s,ms,zero,off⟩ := ae
  have pr := law.1.2.1
  have P := law.2.2.1
  obtain ⟨t,ht⟩ := V.cartesian s i
  have mt := law.2.1.2.2.1 _ ⟨_,_,ms,pr.1.2.1,ht⟩
  have zt := tensor_empty (law.2.2.2.1 _ _ _ ms pr.1.2.1 ht) (.inl zero)
  apply split_null V.laws P ma mt zt
  intro z _ dz
  obtain ⟨u,du⟩ := difference V.laws i s
  have mu := pr.1.2.2.1 _ _ _ pr.1.2.1 ms du
  have hp : Panel V a u z := by
    intro j
    rw [dz]
    refine and_congr_right fun mj => ?_
    obtain ⟨x,y,mx,my,rfl⟩ := (law.2.1.1 _).mp (event_subset P.1 ma _ mj)
    refine ⟨fun no => ⟨_,_,rfl,(du _).mpr ⟨mx,fun hit => no ((prod_mem ht).mpr ⟨hit,my⟩)⟩⟩,?_⟩
    rintro ⟨X,Y,eq,m⟩ hit
    rw [← (ordered_inj (M := V) eq).1] at m
    exact ((du _).mp m).2 ((prod_mem ht).mp hit).1
  obtain ⟨v,cv⟩ := V.cartesian u V.empty
  have zv := tensor_empty (law.2.2.2.1 _ _ _ mu (sigma_empty pr.1) cv) (.inr pr.2.2.2.1)
  have sub : V.sub (V.app ρ z) (V.app ρ v) := by
    apply section_comparison law ma false _ _ _ _ mu (sigma_empty pr.1) hp cv
    intro x S mx hs
    obtain ⟨m,n⟩ := (du _).mp mx
    obtain ⟨j,hj,h⟩ := off _ m n
    rw [section_eq hs hj,h,pr.2.2.2.1]
    exact fun _ m => m
  rw [zv] at sub
  exact empty_bound (V := V) sub

theorem null_plane_iff (law : Law V i b μ p d ρ) (ma : V.mem a d) :
    V.app ρ a = V.empty ↔ AE V.toSets i b μ (NullSection V i μ a) :=
  ⟨null_to_slices law ma,slices_to_null law ma⟩

end
end IU11121.Spectra.FreshRows
