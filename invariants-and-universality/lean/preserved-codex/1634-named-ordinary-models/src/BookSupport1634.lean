import RawBooking1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H i J A D K F : ZFSet.{u}} {P : Plain M a b c}
    {C : Comparison P O H} (v : Levels M l a b c t)

def Before (M i r : ZFSet.{u}) :=
  ∀ j ∈ M, ∀ x ∈ M, pair j x ∈ r → j ∈ i

def BoundedBook (M i D : ZFSet.{u}) :=
  ∀ x q d e r, pair x (GData q d e r) ∈ D → Before M i r

include B in
theorem AtMost.domains {X Y} (v : Square M K) (xm : X ∈ M)
    (h : AtMost M K D) (s : D ⊆ prod X Y) :
    ∃ E, AtMost M K E ∧ E ⊆ X ∧ ∀ i z, pair i z ∈ D → i ∈ E := by
  let E := ZFSet.sep (fun x => ∃ z ∈ M, pair x z ∈ D) X
  let R := relation D X (fun p x => ∃ z ∈ M, p = pair x z)
  have dm := h.1
  have rm : R ∈ M := B.rel dm xm (by internal_def)
  have em : E ∈ M := B.sep xm (by internal_def)
  refine ⟨E,⟨em,B.image_bound v dm em rm h.2 ?_ ?_⟩,fun _ t => (mem_sep.mp t).1,?_⟩
  · intro p x y a b
    obtain ⟨_,_,_,_,rfl⟩ := rel_mem.mp a
    exact (pair_inj.mp (rel_mem.mp b).2.2.choose_spec.2).1
  · intro x a
    obtain ⟨z,_,im,u⟩ := mem_sep.mp a
    exact ⟨_,u,rel_mem.mpr ⟨u,z,_,im,rfl⟩⟩
  intro i z u
  have m := B.transitive (B.transitive dm u) (mem_pair.mpr (.inr rfl))
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (s u)).1,_,B.transitive m (mem_pair.mpr (.inr rfl)),u⟩

include B in
theorem field_bag {X I} (u : AtMost M K I) (k : I ⊆ C.graph.carrier) (a' : Square M K)
    (r : Ranked M X) (m : FieldG)
    (h : ∀ q d e t, GView C q d e t → m.read d e t ⊆ X ∧ AtMost M K (m.read d e t)) :
    ∃ D, AtMost M K D ∧ D ⊆ X ∧
      ∀ q d e t, GData q d e t ∈ I → m.read d e t ⊆ D := by
  let L := relation I X (GHas M m)
  have lm := graph_field B u.1 r.1 m
  let D := PastRows M X L I
  have dm : D ∈ M := B.past r.1 lm u.1
  have sub : D ⊆ X := fun _ y => (mem_sep.mp y).1
  refine ⟨D,⟨dm,a'.union B r.1 u.1 lm (Ranked.mul B r (a'.rank a'.mem (B.idBound a'.mem)))
    u.2 ?_ dm sub ?_⟩,sub,?_⟩
  · intro p i
    obtain ⟨q,d,e,r,rfl,f⟩ := graph_view C (k i)
    obtain ⟨a,t,b⟩ := h _ _ _ _ f
    exact ⟨_,t,a,b,fun _ _ j => (f.field B m).mp (rel_mem.mp j).2.2⟩
  · intro z j
    obtain ⟨_,i,_,l,p⟩ := mem_sep.mp j
    exact ⟨i,l,p⟩
  intro q d e t i z y
  obtain ⟨_,_,_,_,eq,f⟩ := graph_view C (k i)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj eq
  have l := (h _ _ _ _ f).1 y
  exact mem_sep.mpr ⟨l,_,B.transitive u.1 i,i,rel_mem.mpr ⟨i,l,(f.field B m).mpr y⟩⟩


include B v in
theorem Book.bounded {σ U V} (h : Book P J) (r : SignedBank C.graph (prod b b) b σ U V) :
    ∃ i ∈ c, Listed M J i U V ∧ BoundedBook M i U ∧ BoundedBook M i V := by
  obtain ⟨x,y,z⟩ := v.steps B
  have s := z.base
  have t := r.yes.sum B r.no s
  have sub : U ∪ V ⊆ prod (prod b b) C.graph.carrier :=
    fun _ m => (mem_union.mp m).elim (fun g => r.yesSub g) (fun g => r.noSub g)
  obtain ⟨w,u⟩ := t.right B s (B.space.prod s.mem s.mem) C.graph.carrier_mem sub
  have a' := atoms_size B s
  have rank := Ranked.mul B (v.bc B).2 (s.rank a'.1 a'.2)
  obtain ⟨E,k,es,eh⟩ := field_bag B (C := C) w (fun _ t => (mem_sep.mp t).1)
    s rank .signs (by
      intro q d e r g
      have s' : AtMost M omega r := ⟨g.entries.1,x.reduce B g.entries.1 g.entries.2.2⟩
      exact ⟨g.entries.2.1,(s'.up B x).up B y⟩)
  obtain ⟨Y,ym,ys,yh⟩ := k.domains B s z.mem es
  have om := z.next.2.1.1.1 _ z.next.1 _ (y.next.2.1.1.1 _ y.next.1 _ x.next.1)
  obtain ⟨j,jc,g⟩ := z.bound_set B om ym ys
  obtain ⟨i,ic,l,n⟩ := h.later C r j ⟨B.transitive z.mem jc,B.short z.next s.mem z.mem jc⟩
  have ji := (z.next.2.1.1.2.2 i ic j jc).resolve_left n
  have all : BoundedBook M i (U ∪ V) := by
    intro x q d e r o j' _ z' _ m
    have a := g (yh _ _ (eh q d e r (u _ _ o) m))
    exact ji.elim (fun e => e.symm ▸ a) (fun t => z.next.2.1.1.2.1 _ ic _ t _ a)
  exact ⟨i,ic,l,fun _ _ _ _ _ a => all _ _ _ _ _ (mem_union.mpr (.inl a)),
    fun _ _ _ _ _ a => all _ _ _ _ _ (mem_union.mpr (.inr a))⟩

end IU1634.Internal
