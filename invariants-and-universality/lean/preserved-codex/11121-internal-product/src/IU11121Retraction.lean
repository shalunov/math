import IU11121Preimages
/-! Both coordinate restriction and the right inverse filling unused
bits by zero are actual measurable maps between the generated spaces. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def Restricts (V : ZFCModel.{0}) (x s f : V.obj) :=
  ∀ r, V.mem r x → ∀ i, V.mem i s → V.app (V.app f r) i = V.app r i

def Fills (V : ZFCModel.{0}) (y j s g : V.obj) :=
  ∀ w, V.mem w y → Pads V j s w (V.app g w)

theorem restriction (alg : Algebra V j x b) (cut : Algebra V s y c) (sub : V.sub s j) :
    ∃ f, Meas V.toSets x b y c f ∧ Restricts V x s f := by
  obtain ⟨r,hr⟩ := V.relate x y (V.env s)
    (fun z => ∀ i, V.mem i (z 2) → ∃ a, V.atPair (z 0) i a ∧ V.atPair (z 1) i a)
    (by int16410)
  obtain ⟨f,m,h⟩ := select hr (by
    intro w hw
    obtain ⟨a,ma,eq⟩ := restrict_map (V := V) ((alg.1 _).mp hw) sub
    exact ⟨a,(cut.1 _).mpr ma,fun i hi => ⟨_,(eq i hi).symm ▸
      (((alg.1 _).mp hw).2 i (sub i hi)).2,(ma.2 _ hi).2⟩⟩)
  have ev : Restricts V x s f := by
    intro t ht i hi
    obtain ⟨z,tz,fz⟩ := h _ ht i hi
    exact (map_at ((cut.1 _).mp (m.2 _ ht).1) fz).trans (map_at ((alg.1 _).mp ht) tz).symm
  refine ⟨f,basic_meas cut alg.2.1 m ?_,ev⟩
  rintro a ⟨u,w,fin,mw,cy⟩
  obtain ⟨e,he,ct,_⟩ := cylinder alg (u := u) ⟨fun i hi => sub i (fin.1 i hi),fin.2⟩ mw
  refine ⟨e,he,fun z => ?_⟩
  rw [ct,cy]
  exact ⟨fun h => ⟨h.1,(m.2 _ h.1).1,fun i hi => (ev _ h.1 i (fin.1 _ hi)).trans (h.2 i hi)⟩,
    fun h => ⟨h.1,fun i hi => (ev _ h.1 i (fin.1 _ hi)).symm.trans (h.2.2 i hi)⟩⟩

theorem filler (alg : Algebra V j x b) (cut : Algebra V s y c) (sub : V.sub s j) :
    ∃ g, V.Map g y x ∧ Fills V y j s g := by
  obtain ⟨r,hr⟩ := V.relate y x (push j (push s (V.env V.empty)))
    (fun z => ∀ i, V.mem i (z 2) →
      (V.mem i (z 3) → ∃ w, V.atPair (z 0) i w ∧ V.atPair (z 1) i w) ∧
      (¬ V.mem i (z 3) → V.atPair (z 1) i (z 4))) (by int16410)
  obtain ⟨g,m,h⟩ := select hr (by
    intro a ha
    have ma := (cut.1 _).mp ha
    obtain ⟨t,mt,p⟩ := pad (V := V) sub ma
    refine ⟨t,(alg.1 _).mpr mt,fun i hi => ⟨fun l => ?_,fun n => ?_⟩⟩
    · exact ⟨_,(ma.2 _ l).2,(p _ hi).1 l ▸ (mt.2 _ hi).2⟩
    · exact (p _ hi).2 n ▸ (mt.2 _ hi).2)
  refine ⟨g,m,?_⟩
  intro a ha i hi
  have mt := (alg.1 _).mp (m.2 a ha).1
  have p := h a ha i hi
  refine ⟨fun l => ?_,fun n => map_at mt (p.2 n)⟩
  obtain ⟨z,az,tz⟩ := p.1 l
  exact (map_at mt tz).trans (map_at ((cut.1 _).mp ha) az).symm

theorem filler_meas (alg : Algebra V j x b) (cut : Algebra V s y c) (sub : V.sub s j) :
    ∃ g, Meas V.toSets y c x b g ∧ Fills V y j s g := by
  obtain ⟨g,m,h⟩ := filler alg cut sub
  refine ⟨g,basic_meas alg cut.2.1 m ?_,h⟩
  rintro e ⟨u,a,fin,ma,cy⟩
  by_cases ok : ∀ i, V.mem i u → ¬ V.mem i s → V.app a i = V.empty
  · obtain ⟨v,t⟩ := Forcing.intersection V.laws u s
    have vu : V.sub v u := fun z hz => ((t z).mp hz).1
    have vs : V.sub v s := fun z hz => ((t z).mp hz).2
    have fv := smaller_domain (V := V) fin vu vs
    obtain ⟨d,md,ev⟩ := restrict_map (V := V) ma vu
    obtain ⟨w,hw,ct,_⟩ := cylinder cut fv md
    refine ⟨w,hw,fun z => ?_⟩
    rw [ct,cy]
    constructor
    · rintro ⟨zy,all⟩
      refine ⟨zy,(m.2 _ zy).1,fun i hi => ?_⟩
      have p := h z zy i (fin.1 i hi)
      by_cases l : V.mem i s
      · have iv := (t i).mpr ⟨hi,l⟩
        exact (p.1 l).trans ((all i iv).trans (ev i iv))
      · exact (p.2 l).trans (ok i hi l).symm
    · rintro ⟨zy,_,all⟩
      exact ⟨zy,fun i hi => ((h z zy i (fin.1 _ (vu _ hi))).1 (vs _ hi)).symm.trans
        ((all i (vu _ hi)).trans (ev i hi).symm)⟩
  · refine ⟨_,event_empty cut,fun z => ?_⟩
    rw [cy]
    exact iff_of_false (V.laws.empty_spec _) (fun a => ok fun i hi n =>
      (a.2.2 i hi).symm.trans ((h z a.1 i (fin.1 _ hi)).2 n))

theorem right_inverse (cut : Algebra V s y c) (sub : V.sub s j)
    (mf : V.Map f x y) (ef : Restricts V x s f) (mg : V.Map g y x) (eg : Fills V y j s g)
    (hy : V.mem w y) : V.app f (V.app g w) = w := by
  have gx := (mg.2 w hy).1
  apply V.map_ext ((cut.1 _).mp (mf.2 _ gx).1) ((cut.1 _).mp hy)
  exact fun i hi => (ef _ gx i hi).trans ((eg w hy i (sub _ hi)).1 hi)

end IU11121.ProductSpace
