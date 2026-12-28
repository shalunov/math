import S4104Quotients
import IU4102CodedObservers
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P X O R p F b D j m i t Y U A z o : V}

/-- A model graph from raw inputs directly to raw classes, with no
demand for a representative lift or a Borel code. -/
structure ClassMap (X R a t : V) : Prop where
  fn : graph t (el X) (cls (el X) (meet R a))
  reflects : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y)

theorem ClassMap.top (g : ClassMap X R a t) {f : V}
    (gf : fam f (cls (el X) (meet R a))) :
    ∀ x y, x ∈ X → y ∈ X → meet R a x y → Observed t f x y := by
  intro x y hx hy e
  obtain ⟨A,xa,ya⟩ := (g.reflects x y hx hy).mpr e
  obtain ⟨z,az⟩ := total gf (typed g.fn xa).2
  exact ⟨A,A,z,xa,ya,az,az⟩

theorem Readers.observed (H : ZF V) (r : Readers X R Q a θ K p D b F)
    (obs : Observations Q a θ K) (g : ClassMap X R a t)
    {f x y B u v : V} (fi : val F i f)
    (xa : val t x A) (yb : val t y B) (au : val b A u) (bv : val b B v) :
    Observed t f x y ↔ rel K i u v := by
  refine Iff.trans ?_ (r.accurate H obs fi au bv)
  refine ⟨?_,fun ⟨z,az,bz⟩ => ⟨A,B,z,xa,yb,az,bz⟩⟩
  rintro ⟨a',b',z,h,l,az,bz⟩
  exact ⟨z,(unique g.fn h xa) ▸ az,(unique g.fn l yb) ▸ bz⟩

/-- Commutative square on the selected ladder. The self-injection m
is built before the cut list and works for every coordinate. -/
def Square (X R a Q p t b m : V) :=
  graph m (row Q a) (row Q a) ∧ inj m ∧
  ∀ x u, val m x u ↔ ∃ s A, s ∈ X ∧ cls (el X) (meet R a) A ∧
    val p s x ∧ val t s A ∧ val b A u

theorem Readers.square (H : ZF V) (r : Readers X R Q a θ K p D b F)
    (G : PrefixGeometry Q a P) (pr : Presentation w X O R a Q P p)
    (g : ClassMap X R a t) : ∃ m, Square X R a Q p t b m := by
  obtain ⟨d,gd,e⟩ := chain H g.fn r.range.graph
  obtain ⟨m,gm,im,em⟩ := descendFaithfully H ⟨D,r.carrier⟩ pr.quotient pr.surj gd (by
    intro x y hx hy
    obtain ⟨u,xu⟩ := total pr.quotient hx
    obtain ⟨v,yv⟩ := total pr.quotient hy
    obtain ⟨A,xa⟩ := total g.fn hx
    obtain ⟨B,yb⟩ := total g.fn hy
    obtain ⟨s,as'⟩ := total r.range.graph (typed g.fn xa).2
    obtain ⟨l,bl⟩ := total r.range.graph (typed g.fn yb).2
    rw [kerEq pr.quotient xu yv,← topKernel G pr xu yv,← g.reflects x y hx hy,
      kerEq g.fn xa yb,kerEq gd ((e _ _).mpr ⟨A,xa,as'⟩) ((e _ _).mpr ⟨B,yb,bl⟩)]
    exact ⟨fun k => unique r.range.graph (k ▸ as') bl,
      fun k => r.range.inj A B l (k ▸ as') bl⟩)
  refine ⟨m,gm,im,fun x u => (em _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,sx,su⟩
    obtain ⟨A,sa,au⟩ := (e _ _).mp su
    exact ⟨s,A,(typed g.fn sa).1,(typed g.fn sa).2,sx,sa,au⟩
  rintro ⟨s,A,_,_,sx,sa,au⟩
  exact ⟨s,sx,(e _ _).mpr ⟨A,sa,au⟩⟩

theorem Readers.exactPullback (H : ZF V) (r : Readers X R Q a θ K p D b F)
    (pr : Presentation w X O R a Q P p) (obs : Observations Q a θ K)
    (g : ClassMap X R a t) (sq : Square X R a Q p t b m)
    (gj : graph j (el θ) (fun k => le k a))
    (cuts : ∀ i f k, val F i f → val j i k →
      ∀ x y, x ∈ X → y ∈ X → (Observed t f x y ↔ meet R k x y)) :
    CutPullback Q a P θ K j m := by
  refine ⟨gj,sq.1,sq.2.1,?_⟩
  intro i k u v l d ik ul vd
  obtain ⟨x,A,hx,_,xu,xa,al⟩ := (sq.2.2 _ _).mp ul
  obtain ⟨y,B,hy,_,yv,yb,bd⟩ := (sq.2.2 _ _).mp vd
  obtain ⟨f,fi⟩ := total r.list.1 (typed gj ik).1
  exact (r.observed H obs g fi xa yb al bd).symm.trans
    ((cuts i f k fi ik x y hx hy).trans (pr.agree k (typed gj ik).2 x y u v xu yv))

/-- The pairing condition is local to the exact internal list F.
The list can have arbitrary ordinal length. -/
def ClassPairs (a X R B E F : V) :=
  ∃ t, ClassMap X R a t ∧ ∀ i f, val F i f → UniformTypes a X R B E t f

variable {W P₀ G₀ K₀ M B F' q : V}
theorem classPairsFromRecoding (ls : MapList X R a θ F) (ot : ord θ)
    (rc : PairRecoding w a X O R B E) : ClassPairs a X R B E F := by
  obtain ⟨_,t,c,u⟩ := rc θ F ot ls
  exact ⟨t,⟨c.classes,c.kernel⟩,u⟩

theorem Readers.pullbackOfPairs (H : ZF V) {L₀ C₀ Q₀ : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L₀) (tw : tower w a L₀ C₀ E Q₀)
    (raw : FixedDiagram w a L₀ C₀ E Q₀ W P₀ A G₀ K₀ M X B F' R Y q O)
    (r : Readers X R Q a θ K p D b F) (G : PrefixGeometry Q a P)
    (pr : Presentation w X O R a Q P p) (obs : Observations Q a θ K)
    (u : ClassPairs a X R B E F) :
    ∃ j m, CutPullback Q a P θ K j m ∧
      ∃ t, ClassMap X R a t ∧ Square X R a Q p t b m ∧
        ∀ i f k, val F i f → (val j i k ↔ SplitCut a X R t f k) := by
  obtain ⟨t,g,h⟩ := u
  obtain ⟨m,sq⟩ := r.square H G pr g
  obtain ⟨d,rich⟩ := raw.richPoint H hw ha lad tw
  obtain ⟨j',gj,ej⟩ := internalCutList (X:=X) (R:=R) (t:=t) H ha r.list.1
  refine ⟨j',m,r.exactPullback H pr obs g sq gj ?_,t,g,sq,ej⟩
  intro i f k fi ik
  have gf := r.list.2 i f fi
  exact raw.exactSplitCut H ha rich g.fn gf
    (raw.uniformRankOfTypes H hw ha lad tw g.fn gf (h _ _ fi))
    (g.top gf) ((ej i f k fi).mp ik)

end IU4104.Successive
