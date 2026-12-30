import SharpActualEMFrontMin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}

variable {G : SharpEMDecoder V} {l : V.obj}

/-- Slide the smaller first name anywhere in the half-open interval
of Y. All later names stay fixed, and the entire internal type of
the lower assignment is preserved. -/
theorem SharpEMFrontMin.slide (mn : SharpEMFrontMin G A Y W T j p)
    (og : V.Ordinal γ) (ag : V.sub A γ) (ord : ∀ x, V.mem x Y → V.Ordinal x ∧ V.mem γ x)
    (yw : V.sub Y W) (f : SharpEMFront V Y W i j n s t)
    (ab : sharpEMReadPair V A W i n s t a b)
    (ly : V.mem l Y) (il : i = l ∨ V.mem i l) (lj : V.mem l j) :
    ∃ u r, SharpEMFront V Y W l j n s u ∧
      (∀ h, V.mem h n → h ≠ V.empty → V.app u h = V.app t h) ∧
      sharpEMReadPair V A W l n s u a r ∧
      ∀ c, V.mem c G.C → (V.atPair T c b ↔ V.atPair T c r) := by
  rcases il with rfl|il
  · exact ⟨_,_,f,fun _ _ _ => rfl,ab,fun _ _ => Iff.rfl⟩
  have oo := fun x xy => (ord x xy).1
  obtain ⟨u,lu,ul,rest,later,upper⟩ := sharp_actual_em_first oo f.base f.len f.upper
    f.lower f.zero f.lo f.rest ly (yw _ ly) il (f.hi.symm ▸ lj)
  obtain ⟨r,rm,ar,br⟩ := sharp_actual_em_tuple_assign og ag ord f.base f.len
    f.upper f.lower lu ab.1 ab.2.1 ab.2.2
  have small : SharpEMFront V Y W i l n u t :=
    ⟨f.base,f.len,f.zero,lu,f.lower,ul,f.lo,il,rest⟩
  have big : SharpEMFront V Y W l j n s u :=
    ⟨ly,f.len,f.zero,upper,later,f.hi,ul,lj,
      fun h hn ne => (f.rest h hn ne).trans (rest h hn ne).symm⟩
  refine ⟨u,r,big,rest,⟨ab.1,rm,fun h hw =>
    sharp_actual_em_range_widen oo ly il _ _ (ar _ hw)⟩,?_⟩
  intro c cc
  exact Classical.byContradiction fun diff => mn.earlier l c ly lj cc
    ⟨_,_,_,_,r,b,small,⟨rm,ab.2.1,sharp_actual_em_tuple_symm br⟩,fun e => diff e.symm⟩

theorem SharpEMRealizationTest.low_ord (q : SharpEMRealizationTest V A γ k v σ L Y H) :
    ∀ x, V.mem x Y → V.Ordinal x ∧ V.mem γ x := fun _ xy =>
  ⟨(q.ord xy).1,(q.ord xy).2.1⟩

theorem SharpEMRealizationTest.low_sub (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D E T) : V.sub Y W := by
  have vw := (sharp_actual_em_history_mark q.facts.mark cut.1.1 (q.tail.ord _ q.hv).2
    (sharp_actual_em_order_last cut.1.2)).2.2.1
  exact fun _ xy => vw _ (q.ord xy).2.2.1

end IU13B2.Dyadic.InternalTree.Loom
