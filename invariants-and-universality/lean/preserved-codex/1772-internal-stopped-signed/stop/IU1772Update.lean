import IU1772Factor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! Exact coordinate projection. A single graph update lifts every
strengthening, with equality of its projected condition. -/

def fiber (U A i : ZFSet.{u}) := ZFSet.sep (fun a => pair i a ∈ A) U

theorem fiber_iff : x ∈ fiber U A i ↔ x ∈ U ∧ pair i x ∈ A := mem_sep

def put (D U i x p : ZFSet.{u}) := prod {i} {x} ∪ part (D \ {i}) U p

theorem put_here : pair i y ∈ put D U i x p ↔ y = x := by
  rw [put,mem_union,pair_mem_prod,part_pair,mem_sdiff,mem_singleton,mem_singleton]
  simp

theorem put_away {j : ZFSet.{u}} (hj : j ∈ D) (ne : j ≠ i) (hy : y ∈ U) :
    pair j y ∈ put D U i x p ↔ pair j y ∈ p := by
  rw [put,mem_union,pair_mem_prod,part_pair,mem_sdiff]
  simp [hj,ne,hy]

theorem single_sub (hi : i ∈ D) : ({i} : ZFSet.{u}) ⊆ D :=
  fun _ h => (mem_singleton.mp h).symm ▸ hi

namespace Bank
variable (b : Bank M D U A R)
include b

theorem fiber_mem (hi : i ∈ D) : fiber U A i ∈ M := by
  have v := two (b.space.down b.dom hi) b.allowed
  obtain ⟨F,hf,e⟩ := select b.space b.res v (Test.edge b.space (parameter v 0) input (parameter v 1))
  have eq : F = fiber U A i := ZFSet.ext fun _ => (e _).trans fiber_iff.symm
  exact eq ▸ hf

def site (hi : i ∈ D) : InternalForcing M where
  down := b.space.down
  carrier := fiber U A i
  orderCode := pairSep (AtLe R i) (fiber U A i) (fiber U A i)
  carrier_mem := b.fiber_mem hi
  order_mem := by
    have v := two (b.space.down b.dom hi) b.leBank
    exact relation b.space (b.fiber_mem hi) (b.fiber_mem hi) v _
      (atTest b.space (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  order_sub := rel_sub
  refl := by
    intro p
    have a := fiber_iff.mp p.property
    exact rel_pair.mpr ⟨p.property,p.property,b.refl hi a.1 a.2⟩
  trans := by
    intro p q r h k
    have a := fiber_iff.mp p.property
    have c := fiber_iff.mp q.property
    have d := fiber_iff.mp r.property
    exact rel_pair.mpr ⟨p.property,r.property,b.trans hi a.1 c.1 d.1 a.2 c.2 d.2
      (rel_pair.mp h).2.2 (rel_pair.mp k).2.2⟩

theorem site_le (hi : i ∈ D) {x y : (b.site hi).Conditions} :
    (b.site hi).le x y ↔ AtLe R i x.val y.val :=
  ⟨fun h => (rel_pair.mp h).2.2,fun h => rel_pair.mpr ⟨x.property,y.property,h⟩⟩

theorem coordinate (hi : i ∈ D) (p : b.forcing.Conditions) :
    ∃! y : (b.site hi).Conditions, pair i y.val ∈ p.val := by
  have h := graph_iff.mp p.property
  obtain ⟨x,hx,e⟩ := h.valAt hi
  exact ⟨⟨x,fiber_iff.mpr ⟨hx,h.2.2 e⟩⟩,e,fun _ k => Subtype.ext ((h.2.1.2 i hi).unique k e)⟩

def read (hi : i ∈ D) (p : b.forcing.Conditions) := (b.coordinate hi p).choose

theorem read_edge (hi : i ∈ D) (p : b.forcing.Conditions) : pair i (b.read hi p).val ∈ p.val :=
  (b.coordinate hi p).choose_spec.1

theorem read_code (hi : i ∈ D) :
    let F := pairSep (fun p y => pair i y ∈ p) b.forcing.carrier (b.site hi).carrier
    F ∈ M ∧ IsFunc b.forcing.carrier (b.site hi).carrier F ∧
    ∀ p : b.forcing.Conditions, ∀ y, pair p.val y ∈ F ↔ y = (b.read hi p).val := by
  intro F
  have v := two (b.space.down b.dom hi) b.dom
  have e (p : b.forcing.Conditions) (y : ZFSet.{u}) : pair p.val y ∈ F ↔ y = (b.read hi p).val := by
    unfold F
    rw [rel_pair]
    exact ⟨fun h => ((graph_iff.mp p.property).2.1.2 i hi).unique h.2.2 (b.read_edge hi p),
      fun h => h.symm ▸ And.intro p.property ⟨(b.read hi p).property,b.read_edge hi p⟩⟩
  refine ⟨relation b.space b.graphs_mem (b.fiber_mem hi) v (fun p y => pair i y ∈ p)
    (Test.edge b.space (parameter v 0).up.up Slot.new Slot.new.up),⟨rel_sub,?_⟩,e⟩
  intro p hp
  exact ⟨_,(e ⟨p,hp⟩ _).mpr rfl,fun y h => (e ⟨p,hp⟩ y).mp h⟩

theorem read_mono (hi : i ∈ D) {p q : b.forcing.Conditions} (h : b.forcing.le p q) :
    (b.site hi).le (b.read hi p) (b.read hi q) :=
  (b.site_le hi).mpr ((b.order_read.mp h).2.2 i hi _ (fiber_iff.mp (b.read hi p).property).1
    _ (fiber_iff.mp (b.read hi q).property).1 (b.read_edge hi p) (b.read_edge hi q))

theorem put_mem (hi : i ∈ D) (p : b.forcing.Conditions) (x : (b.site hi).Conditions) :
    put D U i x.val p.val ∈ b.forcing.carrier := by
  have hm := singleton_mem b.space (b.space.down b.dom hi)
  have hx := fiber_iff.mp x.property
  have l := (b.narrow hm (single_sub hi)).constant hx.1 (by
    intro j hj
    rw [mem_singleton.mp hj]
    exact hx.2)
  exact graph_iff.mpr (glue b.space (single_sub hi) (graph_iff.mp l)
    ((graph_iff.mp p.property).part_mem b.space b.res (diff_mem b.space b.dom hm)
      (fun _ h => (mem_sdiff.mp h).1)))

def update (hi : i ∈ D) (p : b.forcing.Conditions) (x : (b.site hi).Conditions) :
    b.forcing.Conditions := ⟨_,b.put_mem hi p x⟩

theorem read_update (hi : i ∈ D) (p : b.forcing.Conditions) (x : (b.site hi).Conditions) :
    b.read hi (b.update hi p x) = x := Subtype.ext (put_here.mp (b.read_edge hi (b.update hi p x)))

theorem update_complete (hi : i ∈ D) (p : b.forcing.Conditions) (x : (b.site hi).Conditions)
    (h : (b.site hi).le x (b.read hi p)) :
    b.forcing.le (b.update hi p x) p ∧ b.read hi (b.update hi p x) = x := by
  have k := graph_iff.mp p.property
  refine ⟨rel_pair.mpr ⟨(b.update hi p x).property,p.property,?_⟩,b.read_update hi p x⟩
  intro j hj a ha c hc e f
  by_cases ne : j = i
  · subst j
    rw [put_here.mp e,(k.2.1.2 i hi).unique f (b.read_edge hi p)]
    exact (b.site_le hi).mp h
  · exact b.reflexive k j hj a ha c hc ((put_away hj ne ha).mp e) f

/-- The pullback of every ground dense set is ground dense.
This says nothing about genericity over an intermediate extension. -/
theorem site_generic (hi : i ∈ D) {G : Set b.forcing.Conditions} (hG : Generic b.forcing G) :
    Generic (b.site hi) (b.read hi '' G) := by
  refine ⟨hG.nonempty.image _,?_,?_,?_⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,h,k⟩ := hG.directed hp hq
    exact ⟨_,⟨r,hr,rfl⟩,b.read_mono hi h,b.read_mono hi k⟩
  · rintro _ x ⟨p,hp,rfl⟩ h
    have e := b.read_update hi p x
    have k := graph_iff.mp p.property
    refine ⟨_,hG.upward hp (q := b.update hi p x)
      (rel_pair.mpr ⟨p.property,(b.update hi p x).property,?_⟩),e⟩
    intro j hj a ha c hc d f
    by_cases ne : j = i
    · subst j
      rw [put_here.mp f,(k.2.1.2 i hi).unique d (b.read_edge hi p)]
      exact (b.site_le hi).mp h
    · exact b.reflexive k j hj a ha c hc d ((put_away hj ne hc).mp f)
  · intro X hm _ dense
    have v := two (b.space.down b.dom hi) hm
    obtain ⟨Y,hy,e⟩ := select b.space b.graphs_mem v (Test.someIn b.space (parameter v 1)
      (Test.edge b.space (parameter v 0).up Slot.new input.up))
    have k (p : b.forcing.Conditions) : p.val ∈ Y ↔ (b.read hi p).val ∈ X := by
      rw [e]
      constructor
      · rintro ⟨_,a,ha,f⟩
        rw [← ((graph_iff.mp p.property).2.1.2 i hi).unique f (b.read_edge hi p)]
        exact ha
      · exact fun h => ⟨p.property,_,h,b.read_edge hi p⟩
    have d (p : b.forcing.Conditions) : ∃ q, b.forcing.le q p ∧ q.val ∈ Y := by
      obtain ⟨x,hx,h⟩ := dense (b.read hi p)
      obtain ⟨le,eq⟩ := b.update_complete hi p x hx
      exact ⟨_,le,(k _).mpr (by rw [eq]; exact h)⟩
    obtain ⟨p,hp,h⟩ := hG.meets hy (fun _ t => ((e _).mp t).1) d
    exact ⟨_,⟨p,hp,rfl⟩,(k p).mp h⟩

end Bank

end MixedBV.Ground.Relative.Native
end
