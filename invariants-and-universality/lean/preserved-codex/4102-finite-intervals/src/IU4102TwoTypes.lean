import IU4102PhysicalTriangles
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- The two colors at the same rank may initially be different.
Orientation reversal needs no third test. -/
def UniformTypes (a X R B E t f : V) : Prop :=
  ∀ i, i ∈ a →
    (∀ x y z u, ForkAt X R B E i x y → ForkAt X R B E i z u →
      (Observed t f x y ↔ Observed t f z u)) ∧
    (∀ x y z u, StrictAt X R B E i x y → StrictAt X R B E i z u →
      (Observed t f x y ↔ Observed t f z u))

theorem FixedDiagram.uniformRankOfTypes (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O t f : V}
    {T : V → Prop}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) T) (gf : fam f T) (un : UniformTypes a X R B E t f) :
    RankUniform a X R t f := by
  intro i l r s m ia sl sm
  obtain ⟨x,y,b,d,xy,xb,yb,xd,bd⟩ := h.physicalTriangles H hw ha lad tw ia
  obtain ⟨fork,strict⟩ := un i ia
  have equal : Observed t f x b ↔ Observed t f x y := by
    constructor
    · intro p
      exact p.join gt gf ((strict x b y b xb yb).mp p).reverse
    · intro p
      exact ((fork x y x d xy xd).mp p).join gt gf ((fork x y b d xy bd).mp p).reverse
  have read (u v : V) (s' : FirstSplit X R i u v) : Observed t f u v ↔ Observed t f x y := by
    by_cases uv : IncludedAt B E i u v
    · have vu : ¬ IncludedAt B E i v u :=
        fun p => s'.2.2.2 ((h.inclusionComparison ia s'.1 s'.2.1).mpr ⟨uv,p⟩)
      exact (strict u v x b ⟨s',uv,vu⟩ xb).trans equal
    · by_cases vu : IncludedAt B E i v u
      · have sym : Observed t f u v ↔ Observed t f v u := ⟨Observed.reverse,Observed.reverse⟩
        exact sym.trans ((strict v u x b ⟨h.splitSymm ha ia s',vu,uv⟩ xb).trans equal)
      · exact fork u v x y ⟨s',uv,vu⟩ xy
  exact (read l r sl).trans (read s m sm).symm

theorem FixedDiagram.uniformTypesOfExact
    {w a L C E Q W P A G K M X B F' R Y q O t f k : V}
    (_h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (H : ZF V) (ha : ord a) (ka : le k a)
    (exact' : ∀ x y, x ∈ X → y ∈ X → (Observed t f x y ↔ meet R k x y)) :
    UniformTypes a X R B E t f := by
  intro i ia
  have color (x y : V) (s : FirstSplit X R i x y) : Observed t f x y ↔ le k i := by
    refine (exact' x y s.1 s.2.1).trans ⟨?_,fun e j jk =>
      s.2.2.1 j (subOfLe (leOrd ha (.inl ia)) e j jk)⟩
    intro m
    exact (compareOrd H (leOrd ha ka) (leOrd ha (.inl ia))).resolve_right
      fun ik => s.2.2.2 (m i ik)
  exact ⟨fun x y z u p r => (color x y p.1).trans (color z u r.1).symm,
    fun x y z u p r => (color x y p.1).trans (color z u r.1).symm⟩

end IU4102.Native
