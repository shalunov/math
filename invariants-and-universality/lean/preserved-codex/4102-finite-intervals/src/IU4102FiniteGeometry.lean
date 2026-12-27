import IU4102FiniteTailUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- Both bounds are on a single raw space. The upper map is built
separately for each entire prefix class. No selector over classes is used. -/
theorem FixedDiagram.finiteIntervals (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∀ u v d, u ∈ v → le v a → tail u v d → d ∈ w →
      (∀ D, cls (el X) (meet R u) D → emb (cls (el D) (meet R v)) (row Q d)) ∧
      ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v)) := by
  intro u v d uv va td dw
  exact ⟨h.upperFromCoding H ha lad tw uv va td
    (fun _ => h.finiteCoding H hw ad ha cnt lad tw uv va td dw),
    h.finiteAttainment H hw ad ha lad tw uv va td dw⟩

theorem FixedDiagram.finiteGeometry (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (aw : a ∈ w)
    (cnt : emb (el a) (el w)) (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∃ b p S, ModelBijection (el Y) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a := by
  obtain ⟨_,b,p,S,bij,bp,pres,base,att⟩ := h.finitePresentation H hw ad ha pa aw lad tw
  refine ⟨b,p,S,bij,bp,pres,base.withForward ?_,att⟩
  intro u v d ou ov ua va nv td
  have uv : u ∈ v := by
    rcases compareOrd H ou ov with (uv|rfl)|vu
    · exact uv
    · exact (nv (fun _ e => e)).elim
    · exact (nv (ou.1 v vu)).elim
  have lv := leOfSub H ov ha va
  have da := leTrans ha (lengthLe H ov td) lv
  have dw : d ∈ w := da.elim ((omegaOrd H hw).1 a aw d) (fun e => e.symm ▸ aw)
  exact h.transportForward H ha base pres (leOfSub H ou ha ua) lv
    (h.finiteIntervals H hw ad ha cnt lad tw u v d uv lv td dw).1

/-- All internally finite tails, including ones beginning arbitrarily
far up a transfinite height. At positive internally finite heights this
also constructs the full transported interval geometry and attainment. -/
theorem actualFiniteGeometry (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O,
      ladder w a L ∧ tower w a L C E Q ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      (∀ u v d, u ∈ v → le v a → tail u v d → d ∈ w →
        (∀ D, cls (el X) (meet R u) D → emb (cls (el D) (meet R v)) (row Q d)) ∧
        ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v))) ∧
      (a ∈ w → ¬ void a → ∃ b p S, ModelBijection (el Y) (row Q a) b ∧
        (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
        Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,_,lad,tw,_,_,_,h⟩ := fixedDiagramExists H hw ad ha cnt
  exact ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,lad,tw,h,h.finiteIntervals H hw ad ha cnt lad tw,
    fun aw pa => h.finiteGeometry H hw ad ha pa aw cnt lad tw⟩

def InfiniteUpper (w a X R C E : V) : Prop :=
  ∀ u v d, u ∈ v → le v a → tail u v d → d ∉ w → d ≠ v → RelativeCoding X R C E u v d

/-- Conditional only. The open geometric hypotheses are confined to
infinite intervals. The canonization input is the literal same-model
one for arbitrary coded lists, not a definability restriction. -/
theorem FixedDiagram.transferFromInfinite (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (up : InfiniteUpper w a X R C E) (lo : InfiniteLower w a X R C E)
    (canon : Simultaneous w X O R a) :
    (∃ L', ladder w a L') ∧
    ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
      ∀ C' E' Q', tower w a L' C' E' Q' →
        ∀ θ rules' U, ord θ → rules rules' θ → sub U θ → bounds Q' a θ rules' U := by
  refine h.conditionalTransfer H hw ad ha pa cnt lad tw ?_ ?_ canon
  · intro u v d uv va td _ ne
    by_cases dw : d ∈ w
    · exact h.finiteCoding H hw ad ha cnt lad tw uv va td dw
    · exact up u v d uv va td dw ne
  · intro u v d uv va td _
    by_cases dw : d ∈ w
    · exact h.finitePlacement H hw ad ha lad tw uv va td dw
    · exact lo u v d uv va td dw

end IU4102.Native
