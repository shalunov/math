import IU4102FiniteTailPlacement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem FixedDiagram.finitePresentation (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (aw : a ∈ w)
    (lad : ladder w a L) (tw : tower w a L C E Q) :
    emb (row Q a) (el Y) ∧ ∃ b p S, ModelBijection (el Y) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X O R a Q S p ∧ PrefixBase Q a S ∧ Attained Q S a := by
  obtain ⟨z,_,zz⟩ := hw.1.1
  obtain ⟨low,b,p,S,bij,bp,pres,base⟩ := h.presentFromZeroPlacement H ha pa lad tw zz
    (h.finitePlacement H hw ad ha lad tw (emptyBelow H zz ha pa) (.inr rfl) (baseTail H zz a ha) aw)
  refine ⟨low,b,p,S,bij,bp,pres,base,?_⟩
  intro u v d uv va td
  rcases uv with uv|rfl
  · have da := leTrans ha (lengthLe H (leOrd ha va) td) va
    have dw : d ∈ w := da.elim ((omegaOrd H hw).1 a aw d) (fun e => e.symm ▸ aw)
    exact h.transportAttainment H ha base pres (.inl (subOfLe ha va u uv)) va
      (rowSet tw.2.2.1 (.inr rfl)) (h.finiteAttainment H hw ad ha lad tw uv va td dw)
  · obtain ⟨D,dx,_⟩ := h.richPoint H hw ha lad tw
    obtain ⟨x,px⟩ := total pres.quotient dx
    exact diagonalAttainment H ha tw base va ⟨x,(typed pres.quotient px).2⟩ td

/-- Realizes all positive internally finite heights without a separately
provided quotient or placement map. The finite-tail result in the first
conjunct applies also at transfinite ambient heights. -/
theorem actualFinitePlacements (H : ZF V) {w a : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O,
      ladder w a L ∧ tower w a L C E Q ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      (∀ d, d ∈ w → DirectedLength a C E X B R d) ∧
      (∀ u v d, u ∈ v → le v a → tail u v d → d ∈ w →
        ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v))) ∧
      (a ∈ w → ¬ void a → emb (row Q a) (el Y) ∧
        ∃ b p S, ModelBijection (el Y) (row Q a) b ∧
          (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
          Presentation w X O R a Q S p ∧ PrefixBase Q a S ∧ Attained Q S a) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,_,lad,tw,_,_,_,h⟩ := fixedDiagramExists H hw ad ha cnt
  exact ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,lad,tw,h,h.finiteDirected H hw ad ha lad tw,
    fun _ _ _ => h.finiteAttainment H hw ad ha lad tw,
    fun aw pa => h.finitePresentation H hw ad ha pa aw lad tw⟩

def InfiniteLower (w a X R C E : V) : Prop :=
  ∀ u v d, u ∈ v → le v a → tail u v d → d ∉ w → RelativePlacing X R C E u v d

/-- Conditional assembly. PairRecoding is equivalent to Simultaneous on
this carrier. No existence of such a recoding is asserted here. -/
theorem FixedDiagram.residualTransfer (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (up : LongerUpper a X R C E) (lo : InfiniteLower w a X R C E)
    (canon : PairRecoding w a X O R B E) :
    (∃ L', ladder w a L') ∧
    ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
      ∀ C' E' Q', tower w a L' C' E' Q' →
        ∀ θ rules' U, ord θ → rules rules' θ → sub U θ → bounds Q' a θ rules' U := by
  refine h.conditionalTransfer H hw ad ha pa cnt lad tw up ?_ ((h.pairCriterion H hw ha lad tw).mp canon)
  intro u v d uv va td _
  by_cases dw : d ∈ w
  · exact h.finitePlacement H hw ad ha lad tw uv va td dw
  · exact lo u v d uv va td dw

end IU4102.Native
