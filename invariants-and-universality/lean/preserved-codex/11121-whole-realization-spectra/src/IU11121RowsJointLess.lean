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


theorem complement_query (bi : BorelI V.toSets i b) (q : V.obj) :
    ∃ w, V.mem w b ∧ ∀ u, V.mem u w ↔ V.mem u i ∧ ¬ V.mem q u := by
  obtain ⟨P,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨f,mf,of'⟩ := onto_of_small (V.omega_square sq)
    ⟨_,(sq _).mpr ⟨_,_,V.laws.infinity.1.1,V.laws.infinity.1.1,rfl⟩⟩
  obtain ⟨a,ma,read⟩ := query_event bi sq mf of' q
  obtain ⟨w,dif⟩ := difference V.laws i a
  exact ⟨w,bi.2.1.2.2.1 _ _ _ bi.2.1.2.1 ma dif,fun u =>
    (dif u).trans (and_congr_right fun m => not_congr (read _ m))⟩

def LevelBox (V : ZFCModel.{0}) (i Q a q t : V.obj) :=
  ∃ s w, ProdSet V.toSets s w t ∧
    (∀ x, V.mem x s ↔ V.mem x i ∧
      ∃ ν v, V.atPair Q x ν ∧ V.atPair ν a v ∧ V.mem q v) ∧
    (∀ u, V.mem u w ↔ V.mem u i ∧ ¬ V.mem q u)

theorem box_read (ker : Kernel V.toSets i b y c Q) (ma : V.mem a c) (mx : V.mem x i) :
    (∃ ν v, V.atPair Q x ν ∧ V.atPair ν a v ∧ V.mem q v) ↔ V.mem q (V.app (V.app Q x) a) := by
  obtain ⟨_,h⟩ := ker.1
  obtain ⟨_,m⟩ := (ker.2.1 _ mx).2.1
  constructor
  · rintro ⟨ν,v,e,k,hit⟩
    rw [← map_at h e] at k
    rw [map_at m k]
    exact hit
  exact fun hit => ⟨_,_,(h.2 _ mx).2,(m.2 _ ma).2,hit⟩

theorem level_box (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (ker : Kernel V.toSets i b y c Q) (ma : V.mem a c) (pq : PosRat V.toSets q) :
    ∃ t, V.mem t d ∧ LevelBox V i Q a q t := by
  obtain ⟨s,ms,ev⟩ := ker.2.2 a q ma pq
  obtain ⟨w,mw,ew⟩ := complement_query bi q
  obtain ⟨t,ct⟩ := V.cartesian s w
  exact ⟨t,prod.2.2.1 _ ⟨_,_,ms,mw,ct⟩,s,w,ct,
    fun x => (ev x).trans (and_congr_right fun mx => (box_read ker ma mx).symm),ew⟩

theorem joint_less (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (ker : Kernel V.toSets i b y c Q) (ma : V.mem a c) :
    ∃ e, V.mem e d ∧ ∀ x u, V.mem x i → V.mem u i →
      (V.atPair e x u ↔ LT V.toSets u (V.app (V.app Q x) a)) := by
  obtain ⟨L,f,hL,mf,of'⟩ := IU11122.ratio_codes V
  obtain ⟨T,hT⟩ := V.relate V.omega d (push f (push i (push Q (V.env a))))
    (fun z => ∃ q, V.atPair (z 2) (z 0) q ∧ LevelBox V (z 3) (z 4) (z 5) q (z 1))
    (by unfold LevelBox ProdSet;sets16410)
  obtain ⟨g,mg,read⟩ := select hT (by
    intro n mn
    obtain ⟨t,mt,h⟩ := level_box bi prod ker ma ((hL _).mp (mf.2 _ mn).1)
    exact ⟨t,mt,_,(mf.2 _ mn).2,h⟩)
  obtain ⟨e,me,un⟩ := union_event prod.2.1 mg
  refine ⟨e,me,?_⟩
  intro x u mx mu
  have cu := interval_cut bi.1 mu
  have cv := (ker.2.1 _ mx).2.2.1 _ ma
  have ev (n) (mn : V.mem n V.omega) :
      V.atPair (V.app g n) x u ↔ V.mem (V.app f n) (V.app (V.app Q x) a) ∧ ¬ V.mem (V.app f n) u := by
    obtain ⟨q,h,s,w,ct,hs,hw⟩ := read _ mn
    change V.atPair f n q at h
    dsimp only [push] at ct hs hw
    unfold Sets.atPair
    rw [map_at mf h,prod_mem ct,hs,hw,and_iff_right mx,and_iff_right mu]
    exact and_congr (box_read ker ma mx) Iff.rfl
  rw [cut_strict cu cv]
  constructor
  · intro hit
    obtain ⟨n,mn,m⟩ := (un _).mp hit
    exact ⟨_,(ev n mn).mp m⟩
  rintro ⟨q,hq,no⟩
  obtain ⟨n,mn,rfl⟩ := of' _ ((hL _).mpr (cv.2.1 _ hq).1)
  exact (un _).mpr ⟨_,mn,(ev _ mn).mpr ⟨hq,no⟩⟩

end
end IU11121.Spectra.FreshRows
