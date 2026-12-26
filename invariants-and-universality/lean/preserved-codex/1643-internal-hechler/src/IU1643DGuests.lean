import IU1643DFunctions

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P} {X Y : Type}

def window (i : X ↪ V) (j : Y ↪ V) := (spanV i j).prod (codes Set.univ)
abbrev Index (i : X ↪ V) (j : Y ↪ V) := ↥(window i j).powerset
def indexMap (i : X ↪ V) (j : Y ↪ V) : Index i j ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

def Restricted (M : Set V) (G : Set P) (i : X ↪ V) (j : Y ↪ V) (R T : V) :=
  ∀ x, i x ∈ M → ∀ y, j y ∈ M → (ZFSet.pair (node M i x) (node M j y) ∈ T ↔
      Holds G R (ZFSet.pair (i x) (j y)))

/-- The possibly large membership table for an arbitrary extension set
is cut down to a fixed ground power set before selecting its labels. -/
theorem restrict_guest (g : Ground D M G) {i : X ↪ V} {j : Y ↪ V} {T : V}
    (s : spanV i j ∈ M) (w : window i j ∈ M) (hT : T ∈ extensionM g) :
    ∃ a : Index i j, a.val ∈ M ∧ Restricted M G i j a.val T := by
  obtain ⟨R,hR,e⟩ := extension_graphs g s hT
  have sub : R ∩ window i j ⊆ window i j := fun _ h => (ZFSet.mem_inter.mp h).2
  refine ⟨⟨_,ZFSet.mem_powerset.mpr sub⟩,intersection g hR w,?_⟩
  intro x hx y hy
  unfold node
  rw [← π_pair g hx hy,e _ (pair_in g hx hy) (span_mem i j x y)]
  constructor
  · rintro ⟨p,hp,b⟩
    exact ⟨p,hp,ZFSet.mem_inter.mpr ⟨b,ZFSet.pair_mem_prod.mpr
      ⟨span_mem i j x y,(mem_codes ..).mpr (Set.mem_univ p)⟩⟩⟩
  · rintro ⟨p,hp,b⟩
    exact ⟨p,hp,(ZFSet.mem_inter.mp b).1⟩

def normalize (D : Book) (i : X ↪ V) (j : Y ↪ V) (base : Y) (a : Index i j) : Fn D X Y :=
  resolve D (fun x p y => Has a.val (ZFSet.pair (i x) (j y)) p) base

theorem interpreted (g : Ground D M G) {i : X ↪ V} {j : Y ↪ V} {T : V}
    {a : Index i j} (ha : a.val ∈ M) (ht : MapOn (axis M i) (axis M j) T)
    (h : Restricted M G i j a.val T) (base : Y)
    (ans : answers i j (normalize D i j base a) ∈ M)
    (qry : queries i (normalize D i j base a) ∈ M) :
    Evaluates M G i j (normalize D i j base a) T := by
  have back (x : X) (hx : i x ∈ M) (y : Y) (hy : j y ∈ M)
      (p : P) (hp : p ∈ G) (a' : (normalize D i j base a).val x p y) :
      ZFSet.pair (node M i x) (node M j y) ∈ T := by
    unfold normalize at a'
    rcases resolved a' with old|no
    · exact (h x hx y hy).mpr (old_witness g ha (pair_in g hx hy) hp old)
    obtain ⟨v,hv,b⟩ := read_map ht (node_axis hx)
    obtain ⟨z,hz,rfl⟩ := lift_axis hv
    obtain ⟨q,hq,e⟩ := (h x hx z hz).mp b
    obtain ⟨r,_,l,m⟩ := g.generic.directed _ hp _ hq
    exact False.elim (no _ l z ⟨q,m,e⟩)
  intro x hx y hy
  constructor
  · intro b
    obtain ⟨z,hz,p,hp,d⟩ := name_witness g ans qry x hx
    have eq := same_value ht (node_axis hx) (back x hx z hz p hp d) b
    have e := j.injective (π_inj g hz hy eq)
    exact ⟨p,hp,e ▸ d⟩
  · rintro ⟨p,hp,d⟩
    exact back _ hx _ hy _ hp d

/-- A finite collection of ground parameters suffices for all the
members of a set-indexed system of total names at once. -/
def support {B : Type*} [Small.{0} B] (i : X ↪ V) (j : Y ↪ V)
    (l : B ↪ V) (f : B → Fn D X Y) : Set V :=
  {spanV i j,graph l (fun b => answers i j (f b)),graph l (fun b => queries i (f b)),
    graph l (fun b => table i j (f b))}

theorem small_support {B : Type*} [Small.{0} B] (i : X ↪ V) (j : Y ↪ V)
    (l : B ↪ V) (f : B → Fn D X Y) : (support i j l f).Countable :=
  (((Set.countable_singleton _).insert _).insert _).insert _

theorem support_mem (g : Ground D M G) {B : Type*} [Small.{0} B] {i : X ↪ V} {j : Y ↪ V}
    {l : B ↪ V} {f : B → Fn D X Y} (h : support i j l f ⊆ M) {b : B} (hb : l b ∈ M) :
    spanV i j ∈ M ∧ answers i j (f b) ∈ M ∧ queries i (f b) ∈ M ∧ table i j (f b) ∈ M := by
  simp only [support,Set.insert_subset_iff,Set.singleton_subset_iff] at h
  exact ⟨h.1,lookup_closed g (i := l) (t := b) (f := fun z => answers i j (f z)) h.2.1 hb,
    lookup_closed g (i := l) (t := b) (f := fun z => queries i (f z)) h.2.2.1 hb,
    lookup_closed g (i := l) (t := b) (f := fun z => table i j (f z)) h.2.2.2 hb⟩

theorem realize_family (g : Ground D M G) {B : Type*} [Small.{0} B] {i : X ↪ V} {j : Y ↪ V}
    {l : B ↪ V} {f : B → Fn D X Y} (h : support i j l f ⊆ M) {b : B} (hb : l b ∈ M) :
    ∃ T ∈ extensionM g, MapOn (axis M i) (axis M j) T ∧ Evaluates M G i j (f b) T := by
  obtain ⟨s,a,q,t⟩ := support_mem g h hb
  exact actual_function g s a q t

end
end InvariantsUniversality.FixedMoving.Decoder
