import IU11121RowsDual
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


theorem inc_upper (law : Law V i b μ p d ρ)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (bal : ∀ n, V.mem n V.omega → Balance V i b μ ρ (V.app f n)) :
    Compare V false i b μ ρ a := by
  intro u v e t mu mv h k cmp
  obtain ⟨T,hT⟩ := V.relate V.omega d (push f (V.env u))
    (fun z => ∃ A, V.atPair (z 2) (z 0) A ∧ Panel V A (z 3) (z 1))
    (by unfold Panel;sets16410)
  obtain ⟨g,mg,ev⟩ := select hT (by
    intro n mn
    obtain ⟨s,ms,hs⟩ := panel_event law (mf.2 _ mn).1 mu
    exact ⟨_,ms,_,(mf.2 _ mn).2,hs⟩)
  have hg (n) (mn : V.mem n V.omega) : Panel V (V.app f n) u (V.app g n) := by
    obtain ⟨A,pair,pan⟩ := ev n mn
    change V.atPair f n A at pair
    rw [map_at mf pair]
    exact pan
  have gi : Inc V.toSets g := by
    intro n mn z m
    obtain ⟨hit,mem⟩ := (hg n mn z).mp m
    exact (hg _ (V.laws.infinity.1.2 _ mn) _).mpr ⟨inc _ mn _ hit,mem⟩
  have gu : UnionSeq V.toSets g e := by
    intro z
    rw [h,un]
    exact ⟨fun ⟨⟨n,mn,hit⟩,mem⟩ => ⟨_,mn,(hg _ mn _).mpr ⟨hit,mem⟩⟩,
      fun ⟨n,mn,m⟩ => ⟨⟨_,mn,((hg _ mn _).mp m).1⟩,((hg _ mn _).mp m).2⟩⟩
  have ma := law.2.1.2.1.2.2.2 _ _ mf un
  intro q hit
  obtain ⟨n,mn,read⟩ := (law.2.2.1.2.2.2.2.2.2 _ _ mg gi gu q).mp hit
  refine bal _ mn false _ _ _ _ mu mv (hg _ mn) k ?_ q read
  intro x S mx sec
  have xi := event_subset law.1.2.1.1 mu _ mx
  obtain ⟨F,mF,val⟩ := sections law.1.2.1.1 law.2.1 ma
  have sub : V.sub S (V.app F x) := by
    intro j m
    obtain ⟨mj,hj⟩ := (sec _).mp m
    exact (val x xi _).mpr ⟨mj,(un _).mpr ⟨_,mn,hj⟩⟩
  exact fun z mz => cmp _ _ mx (val _ xi) _
    (IU11122.measure_mono law.1.2.1 (section_measured law (mf.2 _ mn).1 xi sec) (mF.2 _ xi).1 sub z mz)

theorem inc_slice (law : Law V i b μ p d ρ)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (mx : V.mem x i) (sec : SectionAt V.toSets i a x s) :
    ∃ k, V.Map k V.omega b ∧ Inc V.toSets k ∧ UnionSeq V.toSets k s ∧
      ∀ n, V.mem n V.omega → SectionAt V.toSets i (V.app f n) x (V.app k n) := by
  obtain ⟨h,mh,val⟩ := slice_map law.1.2.1.1 law.2.1 mx
  obtain ⟨k,mk,hk⟩ := gather mh.1 mf (fun n mn => mh.2 _ (mf.2 _ mn).1)
  have ev (n) (mn : V.mem n V.omega) : SectionAt V.toSets i (V.app f n) x (V.app k n) := by
    intro z
    exact (hk n mn z).trans (and_congr_right fun mz => by rw [val _ mz])
  refine ⟨_,mk,?_,?_,ev⟩
  · intro n mn z m
    obtain ⟨mz,hit⟩ := (ev _ mn _).mp m
    exact (ev _ (V.laws.infinity.1.2 _ mn) _).mpr ⟨mz,inc _ mn _ hit⟩
  intro z
  rw [sec,un]
  exact ⟨fun ⟨mz,n,mn,hit⟩ => ⟨_,mn,(ev _ mn _).mpr ⟨mz,hit⟩⟩,fun ⟨n,mn,m⟩ =>
    ⟨((ev _ mn _).mp m).1,_,mn,((ev _ mn _).mp m).2⟩⟩

end
end IU11121.Spectra.FreshRows
