import IU1643DCharts

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

/-- A graph is the whole function, with no junk outside its domain. -/
def MapOn (X Y f : V) :=
  (∀ z ∈ f, ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pair x y) ∧
  (∀ x ∈ X, ∃! y, ZFSet.pair x y ∈ f)

theorem read_map {X Y f x : V} (h : MapOn X Y f) (hx : x ∈ X) :
    ∃ y ∈ Y, ZFSet.pair x y ∈ f := by
  obtain ⟨y,a,_⟩ := h.2 _ hx
  obtain ⟨u,_,v,hv,e⟩ := h.1 _ a
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  exact ⟨_,hv,a⟩

theorem same_value {X Y f x y z : V} (h : MapOn X Y f) (hx : x ∈ X)
    (a : ZFSet.pair x y ∈ f) (b : ZFSet.pair x z ∈ f) : y = z :=
  (h.2 _ hx).unique a b

variable {D : Book} {M : Set V} {G : Set P} {X Y : Type}

def Evaluates (M : Set V) (G : Set P) (i : X ↪ V) (j : Y ↪ V)
    (f : Fn D X Y) (T : V) :=
  ∀ x, i x ∈ M → ∀ y, j y ∈ M →
    (ZFSet.pair (node M i x) (node M j y) ∈ T ↔ ∃ p ∈ G, f.val x p y)

theorem unique_name (g : Ground D M G) (f : Fn D X Y) {x : X} {y z : Y}
    (a : ∃ p ∈ G, f.val x p y) (b : ∃ p ∈ G, f.val x p z) : y = z := by
  obtain ⟨p,hp,u⟩ := a
  obtain ⟨q,hq,v⟩ := b
  obtain ⟨r,_,l,m⟩ := g.generic.directed _ hp _ hq
  exact f.property.2.1 x r y z (f.property.2.2 _ _ _ _ u l) (f.property.2.2 _ _ _ _ v m)

theorem extension_relation (g : Ground D M G) {i : X ↪ V} {j : Y ↪ V} {R : V}
    (hX : spanV i j ∈ M) (hR : R ∈ M) :
    ∃ T ∈ extensionM g,
      (∀ z ∈ T, ∃ x ∈ axis M i, ∃ y ∈ axis M j, z = ZFSet.pair x y) ∧
      ∀ x, i x ∈ M → ∀ y, j y ∈ M →
        (ZFSet.pair (node M i x) (node M j y) ∈ T ↔ Holds G R (ZFSet.pair (i x) (j y))) := by
  obtain ⟨T,hT,e⟩ := realize_table g (π_world g hX) (π_world g hR)
  refine ⟨T,hT,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,mem,rfl⟩ := (mem_π ..).mp ((e z).mp hz).1
    obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.mp mem
    obtain ⟨u,v⟩ := components g hw
    exact ⟨πM M a,(π_mem g u _).mpr ha,πM M b,(π_mem g v _).mpr hb,π_pair g u v⟩
  · intro x hx y hy
    have m := pair_in g hx hy
    unfold node
    rw [← π_pair g hx hy,e,π_mem g m,and_iff_right (span_mem i j x y)]
    constructor
    · rintro ⟨p,hp,w⟩
      obtain ⟨q,hq,rfl⟩ := represent p
      refine ⟨q,(filter_iff g hq).mp hp,?_⟩
      apply (π_mem g (pair_in g m hq) R).mp
      rw [π_pair g m hq]
      exact w
    · rintro ⟨p,hp,w⟩
      have h := g.generic.sub hp
      refine ⟨_,(filter_iff g h).mpr hp,?_⟩
      have r := (π_mem g (pair_in g m h) R).mpr w
      rw [π_pair g m h] at r
      exact r

def table (i : X ↪ V) (j : Y ↪ V) (f : Fn D X Y) :=
  ZFSet.range fun w : {s : X × Y × P // f.val s.1 s.2.2 s.2.1} =>
    ZFSet.pair (ZFSet.pair (i w.val.1) (j w.val.2.1)) (encode P w.val.2.2)

theorem holds_table (i : X ↪ V) (j : Y ↪ V) (f : Fn D X Y) (x : X) (y : Y) :
    Holds G (table i j f) (ZFSet.pair (i x) (j y)) ↔ ∃ p ∈ G, f.val x p y := by
  simp only [Holds,Has,table,ZFSet.mem_range,ZFSet.pair_inj,i.injective.eq_iff,
    j.injective.eq_iff,(encode P).injective.eq_iff]
  constructor
  · rintro ⟨p,hp,t,⟨rfl,rfl⟩,rfl⟩
    exact ⟨_,hp,t.property⟩
  · rintro ⟨p,hp,u⟩
    exact ⟨p,hp,⟨(x,y,p),u⟩,⟨rfl,rfl⟩,rfl⟩

def answers (i : X ↪ V) (j : Y ↪ V) (f : Fn D X Y) : V :=
  graph i (fun x => graph (encode P) (fun p =>
    if h : ∃ y, f.val x p y then j h.choose else ∅))

def queries (i : X ↪ V) (f : Fn D X Y) : V :=
  graph i (fun x => codes {p | ∃ y, f.val x p y})

theorem name_witness (g : Ground D M G) {i : X ↪ V} {j : Y ↪ V} {f : Fn D X Y}
    (a : answers i j f ∈ M) (q : queries i f ∈ M) (x : X) (hx : i x ∈ M) :
    ∃ y, j y ∈ M ∧ ∃ p ∈ G, f.val x p y := by
  have e := lookup_closed g q hx
  obtain ⟨p,hp,h⟩ := g.meets e (by
    intro r
    obtain ⟨t,y,u,v⟩ := f.property.1 r x
    exact ⟨t,u,y,v⟩)
  change ∃ y, f.val x p y at h
  unfold answers at a
  have link := lookup_closed g a hx
  have w := lookup_closed g (i := encode P) (t := p) link (g.generic.sub hp)
  rw [dite_eq_left h] at w
  exact ⟨h.choose,w,p,hp,h.choose_spec⟩

theorem actual_function (g : Ground D M G) {i : X ↪ V} {j : Y ↪ V} {f : Fn D X Y}
    (s : spanV i j ∈ M) (a : answers i j f ∈ M) (q : queries i f ∈ M)
    (b : table i j f ∈ M) :
    ∃ T ∈ extensionM g, MapOn (axis M i) (axis M j) T ∧ Evaluates M G i j f T := by
  obtain ⟨T,hT,sub,e⟩ := extension_relation g s b
  have ok : Evaluates M G i j f T :=
    fun x hx y hy => (e x hx y hy).trans (holds_table i j f x y)
  refine ⟨T,hT,⟨sub,?_⟩,ok⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := lift_axis hu
  obtain ⟨y,hy,w⟩ := name_witness g a q x hx
  refine ⟨_,(ok x hx y hy).mpr w,?_⟩
  intro v hv
  obtain ⟨l,_,r,hr,t⟩ := sub _ hv
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp t
  obtain ⟨z,hz,rfl⟩ := lift_axis hr
  exact congrArg (node M j) (unique_name g f ((ok x hx z hz).mp hv) w)

end
end InvariantsUniversality.FixedMoving.Decoder
