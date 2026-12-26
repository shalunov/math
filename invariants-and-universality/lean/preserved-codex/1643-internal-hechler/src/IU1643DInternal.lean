import IU1643DGuests

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P} {X Y : Type}

theorem product_axis (g : Ground D M G) (i : X ↪ V) (j : Y ↪ V) :
    axis M (tensor i j) = (axis M i).prod (axis M j) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_prod]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,e,rfl⟩ := lift_axis h
    obtain ⟨hx,hy⟩ := components g (show ZFSet.pair (i x) (j y) ∈ M from e)
    exact ⟨_,node_axis hx,_,node_axis hy,π_pair g hx hy⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := lift_axis hu
    obtain ⟨y,hy,rfl⟩ := lift_axis hv
    unfold node
    rw [← π_pair g hx hy]
    exact node_axis (i := tensor i j) (x := (x,y)) (pair_in g hx hy)

def cell (T x y z : V) := ZFSet.pair (ZFSet.pair x y) z ∈ T

/-- The guests have domain R × C. The two maps are independently
quantified functions in W. The decoder output is the actual color. -/
def Represents (W R C B d T : V) :=
  ∃ a ∈ W, ∃ b ∈ W, MapOn R B a ∧ MapOn C B b ∧
    ∀ x ∈ R, ∀ y ∈ C, ∀ u v z, ZFSet.pair x u ∈ a → ZFSet.pair y v ∈ b →
      cell T x y z → cell d u v z

def Receives (W R C B d : V) :=
  d ∈ W ∧ MapOn (B.prod B) B d ∧
  ∀ T ∈ W, MapOn (R.prod C) B T → Represents W R C B d T

def Universal (W R C B : V) := ∃ d, Receives W R C B d

def rows (M : Set V) := axis M (encode ℕ)
def cols (M : Set V) := axis M (encode A)
def colors (M : Set V) := axis M (encode K)
abbrev gi := tensor (encode ℕ) (encode A)
abbrev di := tensor (encode K) (encode K)

theorem axis_entry (g : Ground D M G) {i : X ↪ V} {j : Y ↪ V}
    {x : X} {y : Y} (hx : i x ∈ M) (hy : j y ∈ M) :
    node M (tensor i j) (x,y) = ZFSet.pair (node M i x) (node M j y) :=
  π_pair g hx hy

theorem simultaneous (g : Ground D M G)
    {d : Host D} {f : Guest D} {a : Fn D ℕ K} {b : Fn D A K} (h : Matches d f a b)
    {n : ℕ} {x : A} {u v y z : K}
    (al : ∃ p ∈ G, a.val n p u) (bl : ∃ p ∈ G, b.val x p v)
    (fy : ∃ p ∈ G, f.val (n,x) p y) (dz : ∃ p ∈ G, d.val (u,v) p z) : z = y := by
  obtain ⟨p,hp,ap⟩ := al
  obtain ⟨q,hq,bq⟩ := bl
  obtain ⟨r,hr,fr⟩ := fy
  obtain ⟨s,hs,ds⟩ := dz
  obtain ⟨t,ht,pt,qt⟩ := g.generic.directed _ hp _ hq
  obtain ⟨w,hw,rw,sw⟩ := g.generic.directed _ hr _ hs
  obtain ⟨j,_,tj,wj⟩ := g.generic.directed _ ht _ hw
  exact h n x j u v y z (a.property.2.2 _ _ _ _ ap (trans tj pt))
    (b.property.2.2 _ _ _ _ bq (trans tj qt)) (f.property.2.2 _ _ _ _ fr (trans wj rw))
    (d.property.2.2 _ _ _ _ ds (trans wj sw))

theorem realizes_equations (g : Ground D M G)
    {d : Host D} {f : Guest D} {a : Fn D ℕ K} {b : Fn D A K} (h : Matches d f a b)
    {U T L R : V}
    (hd : MapOn ((colors M).prod (colors M)) (colors M) U)
    (ht : MapOn ((rows M).prod (cols M)) (colors M) T)
    (du : Evaluates M G di (encode K) d U) (ft : Evaluates M G gi (encode K) f T)
    (hl : L ∈ extensionM g) (hr : R ∈ extensionM g)
    (la : MapOn (rows M) (colors M) L) (rb : MapOn (cols M) (colors M) R)
    (al : Evaluates M G (encode ℕ) (encode K) a L)
    (br : Evaluates M G (encode A) (encode K) b R) :
    Represents (extensionM g) (rows M) (cols M) (colors M) U T := by
  refine ⟨L,hl,R,hr,la,rb,?_⟩
  intro X hx Y hy l r Z xl yr t
  obtain ⟨n,hn,rfl⟩ := lift_axis hx
  obtain ⟨x,hx',rfl⟩ := lift_axis hy
  obtain ⟨l',hl',el⟩ := read_map la hx
  obtain ⟨r',hr',er⟩ := read_map rb hy
  have ll := same_value la hx xl el
  have rr := same_value rb hy yr er
  subst l' r'
  obtain ⟨u,hu,rfl⟩ := lift_axis hl'
  obtain ⟨v,hv,rfl⟩ := lift_axis hr'
  have mem := ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩
  obtain ⟨y',hy',ey⟩ := read_map ht mem
  have yy := same_value ht mem t ey
  subst y'
  obtain ⟨y,hy'',rfl⟩ := lift_axis hy'
  obtain ⟨z',hz',ez⟩ := read_map hd (ZFSet.pair_mem_prod.mpr ⟨hl',hr'⟩)
  obtain ⟨z,hz,rfl⟩ := lift_axis hz'
  have fe := ft (n,x) (pair_in g hn hx') y hy''
  have de := du (u,v) (pair_in g hu hv) z hz
  rw [axis_entry g hn hx'] at fe
  rw [axis_entry g hu hv] at de
  have eq := simultaneous g h ((al n hn u hu).mp xl) ((br x hx' v hv).mp yr)
    (fe.mp ey) (de.mp ez)
  subst z
  exact ez

end
end InvariantsUniversality.FixedMoving.Decoder
