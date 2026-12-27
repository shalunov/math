import IU4102RichPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- Pointwise color constancy on pairs at a specified first difference.
There are no cuts or monotonicity assumptions in this condition. -/
def RankUniform (a X R t f : V) : Prop :=
  ∀ i x y z u, i ∈ a → FirstSplit X R i x y → FirstSplit X R i z u →
    (Observed t f x y ↔ Observed t f z u)

/-- Compare both ends of a later split to a single alternative at an
earlier rank. A good common base suffices, even if the given two
prefixes themselves have no alternatives. -/
theorem FixedDiagram.laterAgreement
    {w a L C E Q W P A G K M X B F' R Y q O i j d x y z u t f : V}
    {T : V → Prop}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (rich : RichPoint a X R d)
    (gt : graph t (el X) T) (gf : fam f T) (un : RankUniform a X R t f)
    (ja : j ∈ a) (ij : le i j)
    (s : FirstSplit X R i x y) (l : FirstSplit X R j z u) (p : Observed t f x y) :
    Observed t f z u := by
  rcases ij with ij|rfl
  · have ia := ha.1 j ja i ij
    obtain ⟨v,sv⟩ := rich.2 i ia
    obtain ⟨b,sb⟩ := rich.2 j ja
    have alt := h.splitExtension ha ia (leOrd ha (.inl ja)) ij sv sb.2.1 sb.2.2.1
    have dv := (un i x y d v ia s sv).mp p
    have bv := (un i x y b v ia s alt).mp p
    exact (un j d b z u ja sb l).mp (dv.join gt gf bv.reverse)
  · exact (un i x y z u ja s l).mp p

theorem SplitCut.sufficient (H : ZF V)
    {a X R t f k x y : V} (cut : SplitCut a X R t f k) (ha : ord a)
    (top : ∀ x y, x ∈ X → y ∈ X → meet R a x y → Observed t f x y)
    (hx : x ∈ X) (hy : y ∈ X) (m : meet R k x y) : Observed t f x y := by
  rcases cut.bound H ha with ka|rfl
  · exact Classical.byContradiction fun n =>
      noSelfMem H k ((cut k).mpr ⟨ka,x,y,hx,hy,m,n⟩)
  · exact top x y hx hy m

theorem FixedDiagram.exactSplitCut (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O d t f k : V} {T : V → Prop}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (rich : RichPoint a X R d)
    (gt : graph t (el X) T) (gf : fam f T) (un : RankUniform a X R t f)
    (top : ∀ x y, x ∈ X → y ∈ X → meet R a x y → Observed t f x y)
    (cut : SplitCut a X R t f k) :
    ∀ x y, x ∈ X → y ∈ X → (Observed t f x y ↔ meet R k x y) := by
  intro x y hx hy
  refine ⟨?_,cut.sufficient H ha top hx hy⟩
  intro p
  apply Classical.byContradiction
  intro n
  obtain ⟨i,ik,s⟩ := firstFailure H (leOrd ha (cut.bound H ha)) hx hy n
  obtain ⟨ia,z,u,hz,hu,m,bad⟩ := (cut i).mp ik
  obtain ⟨j,ja,l⟩ := firstFailure H ha hz hu (fun e => bad (top z u hz hu e))
  have ij : le i j := (compareOrd H (leOrd ha (.inl ia)) (leOrd ha (.inl ja))).resolve_right
    fun ji => l.2.2.2 (m j ji)
  exact bad (h.laterAgreement ha rich gt gf un ja ij s l p)

end IU4102.Native
