import FirstCofinal
/-! First coordinate only. A countable transitive fragment, its real space,
and its assignment order are actual objects of V. No enumeration, generic
or master condition is an input of first_coordinate_master. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {U X S H f a p B w : V.obj}

def RestrictsTo (V : ZFCModel.{0}) (S H : V.obj) (G : Set V.obj) :=
  ∀ p, V.mem p S → (p ∈ G ↔ V.mem p H)

structure FirstMaster (V : ZFCModel.{0}) (U X S p H f a : V.obj) : Prop where
  filter : FilterOver V U S H
  initial : V.mem p H
  rows : V.Map f V.omega S
  starts : V.app f V.empty = p
  generates : Generates V S H f
  master : Master V f a
  literal : a = V.sUnion H
  refines : Refines (first V) a p
  extendsFilter : ∀ q, V.mem q H → Refines (first V) a q
  domain : ∀ x, Has V a x ↔ V.mem x X
  omitted : ∀ q, V.mem q S → ¬V.mem q H → Omitted V f q ∧ Clash V a q
  trace : ∀ {G : Set V.obj}, Generic (first V) G → a ∈ G → RestrictsTo V S H G

theorem union_filter (d : Master V f a) (m : V.Map f V.omega S)
    (h : Generates V S H f) : a = V.sUnion H := by
  apply V.laws.ext
  intro t
  rw [V.laws.union_spec]
  constructor
  · intro b
    obtain ⟨n,hn,k⟩ := (d.union _).mp b
    exact ⟨_,row_in_filter d.desc m h n hn,k⟩
  · rintro ⟨q,hq,k⟩
    obtain ⟨_,n,hn,l⟩ := (h _).mp hq
    exact ((d.lower n hn).trans l).2.2 _ k

theorem from_cofinal (r : Roster V U X S) (g : FilterOver V U S H) (hp : V.mem p H)
    (d : Desc V f) (m : V.Map f V.omega S) (start : V.app f V.empty = p)
    (e : Generates V S H f) : ∃ a, FirstMaster V U X S p H f a := by
  obtain ⟨a,h,hits,miss,seen⟩ := sequence_trace d r.sub (resolved_filter r g m e) (covered_filter r g e)
  have ext (q) (k : V.mem q H) : Refines (first V) a q := by
    obtain ⟨_,n,hn,l⟩ := (e _).mp k
    exact (h.lower _ hn).trans l
  refine ⟨a,g,hp,m,start,e,h,union_filter h m e,ext _ hp,ext,?_,?_,?_⟩
  · intro x
    refine ⟨?_,hits x⟩
    rintro ⟨y,b⟩
    obtain ⟨n,hn,u⟩ := (h.pair _ _).mp b
    obtain ⟨i,j,k,_,z⟩ := ((r.entries _).mp (m.2 _ hn).1).2.1 _ u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) z
    exact k
  · intro q hq no
    have l := (miss q hq).mp (fun k => no ((e _).mpr ⟨hq,k⟩))
    exact ⟨l,(h.block l).1⟩
  · intro G k ha q hq
    exact (seen k ha q hq).trans ((e q).trans (and_iff_right hq)).symm

theorem chosen_coded_master (r : Roster V U X S) (small : Count V U)
    (g : FilterOver V U S H) (hp : V.mem p H) :
    ∃ f, FirstMaster V U X S p H f (V.sUnion H) := by
  obtain ⟨f,d,m,t,e⟩ := coded_cofinal r small g hp
  obtain ⟨a,h⟩ := from_cofinal r g hp d m t e
  exact ⟨f,h.literal ▸ h⟩

theorem scheduled_master (r : Roster V U X S) (hp : V.mem p S)
    (enum : V.Map w V.omega B) (onto : V.Onto w V.omega B)
    (allDense : ∀ D, V.mem D U → DenseIn V S D → V.mem D B) :
    ∃ H f, Walk V S B p f ∧ FirstMaster V U X S p H f (V.sUnion H) := by
  obtain ⟨f,t⟩ := walk_onto r.sub hp enum onto
  obtain ⟨H,g,k,e⟩ := walk_filter t r.sub allDense
  obtain ⟨a,h⟩ := from_cofinal r g k t.desc t.rows t.start e
  exact ⟨H,f,t,h.literal ▸ h⟩

theorem first_coordinate_master (r : Roster V U X S) (small : Count V U) (hp : V.mem p S) :
    ∃ H f, Walk V S U p f ∧ FirstMaster V U X S p H f (V.sUnion H) := by
  obtain ⟨w,m,o⟩ := onto_of_small small ⟨_,r.order⟩
  exact scheduled_master r hp m o (fun _ h _ => h)

theorem FirstMaster.trace_iff (h : FirstMaster V U X S p H f a)
    {G : Set V.obj} (g : Generic (first V) G) : a ∈ G ↔ RestrictsTo V S H G := by
  refine ⟨h.trace g,?_⟩
  intro tr
  obtain ⟨D,d⟩ := decider_set V (pres V).carrier a
  obtain ⟨q,gq,t⟩ := Generic_meet g _ (decide_dense h.master.valid d)
  rcases ((d q).mp t).2 with l|⟨x,y,z,c,b,n⟩
  · exact g.weaker _ gq _ ⟨g.valid _ gq,h.master.valid,l⟩
  · obtain ⟨i,hi,u⟩ := (h.master.pair _ _).mp b
    have row := row_in_filter h.master.desc h.rows h.generates i hi
    have v := (tr _ (h.filter.sub _ row)).mpr row
    obtain ⟨_,_,k,j⟩ := g.directed _ gq _ v
    exact (Clash.blocks (p := q) (q := V.app f i) ⟨x,y,z,c,u,n⟩ k.1 k.2.2 j.2.2).elim

end IU13B2.Dyadic.FirstTrace
