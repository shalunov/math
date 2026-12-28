import ChartGraph1636

/-! Both directions of the Cantor presentation preserve every internal
Borel set. Conjugation of a tuple operation is a measurable real graph. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {E I X G H : Obj U}

def Readable {V : Ultra A} (I X H : Obj V) :=
  Arr H (reals V) X ∧ ∀ B, TupleBorel I X B → ∃ T, Pull H (reals V) B T ∧ OutputBorel T

theorem backward_chart (s : Arr E (product I (naturals U)) (naturals U))
    (a : Arr H (reals U) X) (k : ∀ y t, Edge H y t → Interleaves E t y) :
    Readable I X H := by
  refine ⟨a,fun B b => ?_⟩
  obtain ⟨T,hT⟩ := pull_exists H (reals U) B
  refine ⟨_,hT,fun y hy => ((hT y).mp hy).1,fun M h => ?_⟩
  obtain ⟨N,e⟩ := push_set H (reals U) X M
  have cyl : Cylinders I X N := by
    refine ⟨push_sigma a h.1 e,fun i hi m hm S hs => ?_⟩
    obtain ⟨n,hn,en⟩ := s.value ((pair_iff U ..).mpr ⟨hi,hm⟩)
    obtain ⟨R,r⟩ := pull_exists H (reals U) S
    refine (e S).mpr ⟨fun z hz => ((hs z).mp hz).1,R,h.2 n hn R ?_,r⟩
    intro y
    by_cases hy : y ∈ reals U
    · obtain ⟨t,ht,et⟩ := a.value hy
      rw [r.value a et,hs,and_iff_right ht,and_iff_right hy]
      exact k y t et i m n en
    · rw [r y];exact iff_of_false (fun q => hy q.1) (fun q => hy q.1)
  obtain ⟨_,R,hr,p⟩ := (e _).mp (b.2 N cyl)
  have eq : R = T := ext U fun z => (p z).trans (hT z).symm
  exact eq ▸ hr

def Presentation {V : Ultra A} (I X G H : Obj V) :=
  TupleMeasurable I X G ∧ Readable I X H ∧ ∀ t y, Edge G t y ↔ Edge H y t

theorem presentation (x : FunctionSet X I (reals U)) (e : BitIndex I) :
    ∃ G H, Presentation I X G H := by
  obtain ⟨E,s,j⟩ := e
  obtain ⟨G,b,f,k⟩ := chart_bijection x s j
  obtain ⟨H,a,inv⟩ := inverse U b f
  exact ⟨G,H,forward_chart s b.1 k,
    backward_chart s.1 a (fun y t h => k _ _ ((inv t y).mpr h)),inv⟩

def CantorMap {V : Ultra A} (F : Obj V) :=
  Arr F (reals V) (reals V) ∧ ∀ B, OutputBorel B →
    ∃ T, Pull F (reals V) B T ∧ OutputBorel T

theorem Presentation.conjugate {F : Obj U} (p : Presentation I X G H)
    (m : TupleMeasurable I X F) :
    ∃ R, CantorMap R ∧ ∀ t y z, Edge G t y → (Edge R y z ↔ Edge F t z) := by
  obtain ⟨a,⟨b,read⟩,inv⟩ := p
  obtain ⟨R,r,c⟩ := compose U b m.1
  refine ⟨R,⟨r,?_⟩,?_⟩
  · intro B hB
    obtain ⟨S,s,hs⟩ := m.2 B hB
    obtain ⟨T,t,ht⟩ := read S hs
    refine ⟨T,fun y => ?_,ht⟩
    by_cases hy : y ∈ reals U
    · obtain ⟨x,hx,ex⟩ := b.value hy
      obtain ⟨z,_,ez⟩ := m.1.value hx
      rw [t.value b ex,s.value m.1 ez,and_iff_right hy]
      exact ⟨fun hz => ⟨_,hz,c _ _ _ ex ez⟩,fun ⟨_,hw,ew⟩ => r.unique ew (c _ _ _ ex ez) ▸ hw⟩
    · rw [t y];exact iff_of_false (fun q => hy q.1) (fun q => hy q.1)
  · intro t y z he
    have et := (inv t y).mp he
    refine ⟨fun h => ?_,c _ _ _ et⟩
    obtain ⟨w,_,ew⟩ := m.1.value (a.1.bounds he).1
    rw [r.unique h (c _ _ _ et ew)]
    exact ew
end IU.Model1636.Extension
