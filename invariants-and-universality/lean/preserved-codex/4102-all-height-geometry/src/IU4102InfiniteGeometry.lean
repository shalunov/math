import IU4102InfiniteLower
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- All heights, using the one fixed quotient graph and one prefix family. -/
theorem FixedDiagram.allHeightGeometry (H : ZF V)
    {w a L C E Q W P A G K M X₀ B F' R Y₀ q O z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (zw : z ∈ w) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r) :
    ∃ b p S, ModelBijection (el Y₀) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X₀ O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a := by
  apply h.geometryFromLonger H hw ad ha pa cnt lad tw
  · intro u v d uv va td _ ne
    have dv := (lengthLe H (leOrd ha va) td).resolve_right ne
    exact h.properOffsetCoding H hw ad ha cnt lad tw uv va td (subOfLe ha va d dv)
  · intro u v d uv va td _
    exact h.allOffsetPlacement H hw ad ha cnt lad tw zw zz tr uv va td

/-- The prefix geometry and attainment are unconditional under the
listed internal axioms. The final implication records the exact input
to common descent for this same presentation. -/
theorem actualAllHeightGeometry (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X₀ B F' R Y₀ q O z,
      ladder w a L ∧ tower w a L C E Q ∧ z ∈ w ∧ void z ∧
      (∀ i n r, rel L i n r → TripleRank w a z r) ∧
      FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O ∧
      InfiniteUpper w a X₀ R C E ∧ InfiniteLower w a X₀ R C E ∧
      ∃ b p S, ModelBijection (el Y₀) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X₀ O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a ∧
      (Simultaneous w X₀ O R a → ∀ θ T N, ord θ → legal Q a θ T N →
        ∃ j m, CutPullback Q a S θ N j m) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X₀,B,F',R,Y₀,q,O,z,lad,tw,zw,zz,tr,h⟩ :=
    fixedDiagramExists H hw ad ha cnt
  obtain ⟨b,p,S,bij,bp,pres,geom,att⟩ :=
    h.allHeightGeometry H hw ad ha pa cnt lad tw zw zz tr
  exact ⟨L,C,E,Q,W,P,A,G,K,M,X₀,B,F',R,Y₀,q,O,z,lad,tw,zw,zz,tr,h,
    h.infiniteUpper H hw ad ha cnt lad tw,h.infiniteLower H hw ad ha cnt lad tw zw zz tr,
    b,p,S,bij,bp,pres,geom,att,fun sim _ _ _ oθ leg =>
      commonDescent H geom pres sim oθ leg (rowSet tw.2.2.1 (.inr rfl))⟩


end IU4102.Native
