import IU11121CompileRelations
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable (tb : Tables V i p Q s f T A B D J C)
include tb

theorem Tables.translate (sq : ProdSet V.toSets V.omega V.omega Q)
    (link : ∀ a, V.mem a s → (V.mem a w ↔ V.mem (V.app f a) v)) :
    Sound V i p Q s x y w ↔ Accepts V Q T A B D J C x y v := by
  have m := tb.mf
  have ev (a n) (h : V.atPair f a n) : V.mem a w ↔ V.mem n v := by
    rw [link a (pair_domain m h).1,map_at m h]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro n hn
      have e := ((tb.full _).mp hn).2
      exact (ev _ _ e).mp (h.1 (pair_domain m e).1)
    · intro n q r
      obtain ⟨_,hq,a,e,probe⟩ := (rel_all tb.left _ _).mp r
      exact (ev _ _ e).symm.trans (h.2.1 _ _ (pair_domain m e).1 hq probe)
    · intro n q r
      obtain ⟨_,hq,a,e,probe⟩ := (rel_all tb.right _ _).mp r
      exact (ev _ _ e).symm.trans (h.2.2.1 _ _ (pair_domain m e).1 hq probe)
    · intro n j l r
      obtain ⟨_,_,j',l',a,d,e,eq,en,aj,dl,df⟩ := (rel_all tb.diff _ _).mp r
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      rw [← ev _ _ en,← ev _ _ aj,← ev _ _ dl]
      exact h.2.2.2.1 a d e (pair_domain m aj).1 (pair_domain m dl).1 (pair_domain m en).1 df
    · intro n z r
      obtain ⟨_,_,a,j,an,jz,js,un⟩ := (rel_all tb.joins _ _).mp r
      rw [← ev _ _ an,tb.child_at jz js v,h.2.2.2.2 _ _ (pair_domain m an).1 (pair_domain m jz).1 js un]
      exact exists_congr fun e => and_congr_right fun he => link e (js _ he)
    · rintro n q (r|r)
      · exact ((rel_all tb.left _ _).mp r).2.1
      exact ((rel_all tb.right _ _).mp r).2.1
  intro h
  refine ⟨fun ps => (link _ ps).mpr (h.1 _ ((tb.full _).mpr (m.2 _ ps))),?_,?_,?_,?_⟩
  · intro a q ha hq r
    exact (link _ ha).trans (h.2.1 _ _ ((tb.left.2 _ _ (m.2 _ ha).1 hq).mpr ⟨_,(m.2 _ ha).2,r⟩))
  · intro a q ha hq r
    exact (link _ ha).trans (h.2.2.1 _ _ ((tb.right.2 _ _ (m.2 _ ha).1 hq).mpr ⟨_,(m.2 _ ha).2,r⟩))
  · intro a d e ha hd he df
    rw [link _ he,link _ ha,link _ hd]
    exact h.2.2.2.1 _ _ _ ((tb.diff.2 _ _ (m.2 _ he).1 ((prod_mem sq).mpr
      ⟨(m.2 _ ha).1,(m.2 _ hd).1⟩)).mpr ⟨_,_,_,_,_,rfl,(m.2 _ he).2,(m.2 _ ha).2,(m.2 _ hd).2,df⟩)
  intro a j ha hj js un
  have an := m.2 _ ha
  have jz := m.2 _ hj
  rw [link _ ha,h.2.2.2.2.1 _ _ ((tb.joins.2 _ _ an.1 jz.1).mpr ⟨_,_,an.2,jz.2,js,un⟩),
    tb.child_at jz.2 js v]
  exact exists_congr fun e => and_congr_right fun he => (link e (js _ he)).symm

theorem Tables.lower (sq : ProdSet V.toSets V.omega V.omega Q)
    (pr : ProdSet V.toSets i i p) (h : Determines V i p Q s a) :
    LowerDiagram V i a Q (V.app f a) T A B D J C := by
  intro x y hx hy
  constructor
  · obtain ⟨w,hw⟩ := Sound.canonical pr hx hy s Q
    obtain ⟨v,hv⟩ := V.cut V.omega (push f (V.env w))
      (fun z => ∃ a, V.atPair (z 1) a (z 0) ∧ V.mem a (z 2)) (by sets16410)
    refine ⟨v,fun _ h => ((hv _).mp h).1,(tb.translate sq ?_).mp hw⟩
    intro e he
    have me := tb.mf.2 e he
    refine ⟨fun ew => (hv _).mpr ⟨me.1,e,me.2,ew⟩,?_⟩
    intro m
    obtain ⟨_,u,eq,uw⟩ := (hv _).mp m
    exact tb.equal eq me.2 ▸ uw
  intro v _ hv
  obtain ⟨w,hw⟩ := V.cut s (push f (V.env v))
    (fun z => ∃ n, V.atPair (z 1) (z 0) n ∧ V.mem n (z 2)) (by sets16410)
  have link (e) (he : V.mem e s) : V.mem e w ↔ V.mem (V.app f e) v := by
    rw [hw,and_iff_right he]
    exact ⟨fun ⟨n,en,nv⟩ => (map_at tb.mf en).symm ▸ nv,fun m => ⟨_,(tb.mf.2 _ he).2,m⟩⟩
  exact (link _ h.1).symm.trans (h.2 _ _ _ hx hy ((tb.translate sq link).mpr hv))

end
end IU11121.Spectra
