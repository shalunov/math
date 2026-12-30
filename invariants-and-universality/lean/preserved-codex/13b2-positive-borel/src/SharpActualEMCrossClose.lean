import SharpActualEMCrossHull
import SharpActualEMCrossUnion
import SharpActualEMCrossStable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U W C E S D F T R B n m a b x y c d p N P L : V.obj}

theorem sharpEMCrossStable.over (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (prod : V.Product U W P) (st : sharpEMCrossStable V P G.C U W S T R N)
    (old : ∃ x y, V.mem x U ∧ V.mem y W ∧ V.atPair R x y)
    (lp : V.sub L P) (rl : V.sub R L) (base : sharpEMCross V G.C U W S T L) :
    sharpEMCrossOver V G.C U W S T L N := by
  obtain ⟨B,diag⟩ := V.relate U W (V.env N)
    (fun s => s 0 = s 1 ∧ V.mem (s 0) (s 2)) (by int16410)
  change V.Rel U W B (fun x y => x = y ∧ V.mem x N) at diag
  have union := sharp_actual_em_cross_union prod base lp (fun x xn => by
    obtain ⟨xu,xw,add⟩ := (st x).mp (show V.mem x N from xn)
    exact ⟨xu,xw,fun _ _ hp lh => add _ _ hp (fun _ e => lh _ (rl _ e))⟩) diag
  obtain ⟨M,ext⟩ := sharp_actual_em_cross_over_graph V L N U W
  obtain ⟨x,y,xu,yw,xy⟩ := old
  apply (sharp_actual_em_cross_over ext).mp
  apply sharp_actual_em_cross_complete G f g ⟨x,y,xu,yw,show V.atPair L x y from rl _ xy⟩
  intro n nw a b am bm row
  refine union n nw a b am bm ?_
  intro h hw
  rcases row h hw with yes|⟨hn,new⟩
  · exact .inl yes
  have au := (am.2 _ hw).1
  have bw := (bm.2 _ hw).1
  exact ((ext.2 _ _ au bw).mp new).imp_right (fun e => ⟨hn,(diag.2 _ _ au bw).mpr e⟩)

theorem sharpEMCrossStable.hull (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (prod : V.Product U W P) (st : sharpEMCrossStable V P G.C U W S T R N)
    (old : ∃ x y, V.mem x U ∧ V.mem y W ∧ V.atPair R x y) :
    SharpEMCrossHull V U W N := by
  have le : V.sub N U := fun x xn => ((st _).mp xn).1
  have ri : V.sub N W := fun x xn => ((st _).mp xn).2.1
  refine ⟨le,ri,?_⟩
  intro x i j k l xu xw hi hj hk hl φ left right
  refine (st _).mpr ⟨xu,xw,?_⟩
  intro L M lp rl base _ eq
  obtain ⟨Z,ext⟩ := sharp_actual_em_cross_over_graph V L N U W
  have all := (sharp_actual_em_cross_over ext).mpr (st.over G f g prod old lp rl base)
  have common (z) (zn : V.mem z N) : V.mem z U ∧ V.mem z W ∧ V.atPair Z z z :=
    ⟨le _ zn,ri _ zn,(ext.2 _ _ (le _ zn) (ri _ zn)).mpr (.inr ⟨rfl,zn⟩)⟩
  apply sharp_actual_em_cross_extend G f g ⟨l,l,common _ hl⟩ all
  intro a b au bw ab
  rcases (eq _ _ au bw).mp ab with yes|⟨ex,ey⟩
  · exact sharp_actual_em_cross_slot au bw ((ext.2 _ _ au bw).mpr (.inl yes))
  rw [ex,ey]
  exact ⟨φ,i,j,k,l,i,j,k,l,common _ hi,common _ hj,common _ hk,common _ hl,left,right⟩

end IU13B2.Dyadic.InternalTree.Loom
