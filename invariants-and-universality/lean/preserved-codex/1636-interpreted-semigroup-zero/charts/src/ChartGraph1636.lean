import ChartBits1636

/-! The interleaving is an internal bijection onto the full Cantor
space. Its forward graph is measurable for every Borel output test. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {E I X G : Obj U}

theorem real_ext {y z : Obj U} (hy : y ∈ reals U) (hz : z ∈ reals U)
    (e : ∀ n ∈ naturals U, n ∈ y ↔ n ∈ z) : y = z := by
  exact ext U fun n => ⟨fun h => (e n ((mem_power U ..).mp hy n h)).mp h,
    fun h => (e n ((mem_power U ..).mp hz n h)).mpr h⟩

theorem chart_bijection (x : FunctionSet X I (reals U))
    (s : Surj E (product I (naturals U)) (naturals U))
    (j : Inj E (product I (naturals U)) (naturals U)) :
    ∃ G, Surj G X (reals U) ∧ Inj G X (reals U) ∧
      ∀ t y, Edge G t y → Interleaves E t y := by
  obtain ⟨e,rfl⟩ := onto U E
  obtain ⟨g,d,k⟩ := Local.relation (Q := fun V t y => Interleaves (obj V e) t y)
    (fun t y => (SectionName.raw e).interleaves (.raw t) (.raw y)) U X (reals U)
  have a : Arr g X (reals U) := by
    refine ⟨d,fun t ht => ?_⟩
    obtain ⟨y,hy,p⟩ := interleave_exists j t
    refine ⟨y,⟨hy,(k ..).mpr ⟨ht,hy,p⟩⟩,fun z hz => real_ext hz.1 hy fun n hn => ?_⟩
    obtain ⟨b,hb,eb⟩ := s.2 n hn
    obtain ⟨i,_,m,_,rfl⟩ := (prod_iff U ..).mp hb
    exact (((k ..).mp hz.2).2.2 i m n eb).symm.trans (p i m n eb)
  refine ⟨g,⟨a,?_⟩,⟨a,?_⟩,fun _ _ h => ((k ..).mp h).2.2⟩
  · intro y hy
    obtain ⟨t,f,p⟩ := unweave_exists s.1 y
    exact ⟨_,(x _).mpr f,(k ..).mpr ⟨(x _).mpr f,hy,p⟩⟩
  · intro t ht w hw y et ew
    have f := (x _).mp ht
    have b := (x _).mp hw
    refine Arr.ext f b fun z hz => ?_
    obtain ⟨i,hi,r,hr,rfl⟩ := (prod_iff U ..).mp (f.1 _ hz)
    obtain ⟨u,hu,eu⟩ := b.value hi
    suffices r = u by rw [this];exact eu
    refine real_ext hr hu fun m hm => ?_
    obtain ⟨n,_,en⟩ := s.1.value ((pair_iff U ..).mpr ⟨hi,hm⟩)
    rw [← bit_at_value f (show Edge t i r from hz),← bit_at_value b eu]
    exact (((k ..).mp et).2.2 i m n en).trans (((k ..).mp ew).2.2 i m n en).symm

theorem forward_chart (s : Surj E (product I (naturals U)) (naturals U))
    (a : Arr G X (reals U)) (k : ∀ t y, Edge G t y → Interleaves E t y) :
    TupleMeasurable I X G := by
  apply TupleMap.measurable
  refine ⟨a,fun n hn => ?_⟩
  obtain ⟨b,hb,eb⟩ := s.2 n hn
  obtain ⟨i,hi,m,hm,rfl⟩ := (prod_iff U ..).mp hb
  obtain ⟨g,rfl⟩ := onto U G
  obtain ⟨z,rfl⟩ := onto U n
  obtain ⟨x,rfl⟩ := onto U X
  obtain ⟨T,hT⟩ := Local.cut (S := fun V t => BitAt (obj V g) t (obj V z))
    (fun t => (SectionName.raw g).bit (.raw t) (.raw z)) x
  refine ⟨_,hT U,fun t ht => ((hT U t).mp ht).1,fun M h => h.2 i hi m hm _ ?_⟩
  intro t
  rw [hT]
  refine and_congr_right fun ht => ?_
  obtain ⟨y,_,ey⟩ := a.value ht
  exact (bit_at_value a ey _).trans (k t y ey i m _ eb).symm
end IU.Model1636.Extension
