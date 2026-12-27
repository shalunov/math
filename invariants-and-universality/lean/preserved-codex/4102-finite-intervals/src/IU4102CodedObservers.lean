import IU4102ObserverClasses
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- For every internal list and every Borel self-reduction, construct
one internal cut vector. Every coordinate is sufficient. It is the
least sufficient cut, and it is exact precisely on the coordinates
with constant comparisons inside each of the two oriented types. -/
theorem FixedDiagram.codedObserverCuts (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O θ F₀ r t : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ls : MapList X R a θ F₀) (rc : RecodedClasses w a X O R r t) :
    ∃ j, graph j (el θ) (fun k => le k a) ∧
      ∀ i f k, val F₀ i f → val j i k →
        SplitCut a X R t f k ∧
        (∀ x y, x ∈ X → y ∈ X → meet R k x y → Observed t f x y) ∧
        (∀ l, le l a → (∀ x y, x ∈ X → y ∈ X → meet R l x y → Observed t f x y) → le k l) ∧
        (UniformTypes a X R B E t f ↔
          ∀ x y, x ∈ X → y ∈ X → (Observed t f x y ↔ meet R k x y)) := by
  obtain ⟨d,rich⟩ := h.richPoint H hw ha lad tw
  obtain ⟨j,gj,ej⟩ := internalCutList (X := X) (R := R) (t := t) H ha ls.1
  refine ⟨j,gj,?_⟩
  intro i f k fi ik
  have gf := ls.2 i f fi
  have top := rc.agrees gf
  have cut := (ej i f k fi).mp ik
  have ka := (typed gj ik).2
  refine ⟨cut,fun _ _ => cut.sufficient H ha top,?_,fun un =>
    h.exactSplitCut H ha rich rc.classes gf (h.uniformRankOfTypes H hw ha lad tw rc.classes gf un)
      top cut,h.uniformTypesOfExact H ha ka⟩
  intro l la suf
  exact (compareOrd H (leOrd ha ka) (leOrd ha la)).resolve_right fun lk => by
    obtain ⟨_,x,y,hx,hy,m,n⟩ := (cut l).mp lk
    exact n (suf x y hx hy m)

/-- The remaining simultaneous range problem has no vector of cuts.
The two pair tests are on the actual source evaluators. -/
def PairRecoding (w a X O R B E : V) : Prop :=
  ∀ θ F₀, ord θ → MapList X R a θ F₀ →
    ∃ r t, RecodedClasses w a X O R r t ∧
      ∀ i f, val F₀ i f → UniformTypes a X R B E t f

theorem FixedDiagram.pairCriterion (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) :
    PairRecoding w a X O R B E ↔ Simultaneous w X O R a := by
  constructor
  · intro recode θ F₀ hθ ls
    obtain ⟨r,t,rc,un⟩ := recode θ F₀ hθ ls
    obtain ⟨j,gj,ej⟩ := h.codedObserverCuts H hw ha lad tw ls rc
    refine ⟨r,j,rc.raw,rc.borel,gj,rc.preserves,?_⟩
    intro i f k x y u v D S fi ik xu yv ud vs
    exact (rc.observe xu yv ud vs).symm.trans
      ((ej i f k fi ik).2.2.2.mp (un i f fi) x y (typed rc.raw xu).1 (typed rc.raw yv).1)
  · intro sim θ F₀ hθ ls
    obtain ⟨r,j,gr,br,gj,pr,agree⟩ := sim θ F₀ hθ ls
    obtain ⟨t,rc⟩ := recodedClasses H (h.equivalence (fun _ e => e) (fun _ e => e)) gr br pr
    refine ⟨r,t,rc,?_⟩
    intro i f fi
    obtain ⟨k,ik⟩ := total gj (typed ls.1 fi).1
    apply h.uniformTypesOfExact H ha (typed gj ik).2
    intro x y hx hy
    obtain ⟨u,xu⟩ := total gr hx
    obtain ⟨v,yv⟩ := total gr hy
    obtain ⟨D,xD⟩ := total rc.classes hx
    obtain ⟨S,yS⟩ := total rc.classes hy
    have ud := (rc.read x u D xu).mp xD
    have vs := (rc.read y v S yv).mp yS
    exact (rc.observe xu yv ud vs).trans (agree i f k x y u v D S fi ik xu yv ud vs)

end IU4102.Native
