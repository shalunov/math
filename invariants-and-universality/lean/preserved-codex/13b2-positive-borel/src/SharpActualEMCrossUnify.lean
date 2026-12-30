import SharpActualEMCrossClose
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U W C E S D F T R B n m a b x y c d p N P L : V.obj}

/-- A common closed alphabet, preserving the entire old relation
as well as arbitrary entries of the alphabet itself. -/
theorem sharp_actual_em_cross_unify (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    {rel : V.obj → V.obj → Prop} (r : V.Rel U W R rel)
    (aa : rel A A) (au : V.mem A U) (aw : V.mem A W)
    (base : sharpEMCross V G.C U W S T R) :
    ∃ N, SharpEMCrossHull V U W N ∧ V.mem A N ∧
      (∀ x, V.mem x U → V.mem x W → rel x x → V.mem x N) ∧
      sharpEMCrossOver V G.C U W S T R N := by
  obtain ⟨P,prod⟩ := V.cartesian U W
  obtain ⟨N,st⟩ := sharp_actual_em_cross_stable prod G.C S T R
  change sharpEMCrossStable V P G.C U W S T R N at st
  have rp : V.sub R P := fun z zr => (prod _).mpr (r.1 _ zr)
  have ar := (r.2 _ _ au aw).mpr aa
  have old : ∃ x y, V.mem x U ∧ V.mem y W ∧ V.atPair R x y := ⟨A,A,au,aw,ar⟩
  exact ⟨_,st.hull G f g prod old,st.includes au aw ar,
    fun _ xu xw e => st.includes xu xw ((r.2 _ _ xu xw).mpr e),
    st.over G f g prod old rp (fun _ e => e) base⟩

end IU13B2.Dyadic.InternalTree.Loom
