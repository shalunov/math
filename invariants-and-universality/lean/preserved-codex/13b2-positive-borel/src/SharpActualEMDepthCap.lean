import SharpActualEMDepthRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ b i j t X K W O Q C D E F S T : V.obj} {H : V.obj → Prop}

/-- Common readings follow from any higher comparison cut. -/
theorem sharp_actual_em_depth_triangle (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    {U R N L M : V.obj} (h : sharpEMCutFrame V A t U R N L M)
    (ij : V.mem i j) (jt : V.mem j t)
    (it' : sharpEMNegativeClosed G K U R M) (jt' : sharpEMNegativeClosed G W U R M) :
    sharpEMNegativeClosed G K W Q T := by
  intro p d a y pc dc pd am fail
  have aw := sharp_em_map_widen am (sharp_actual_em_cut_sub f g ij)
  exact it' _ _ _ _ pc dc pd am
    ((sharp_actual_em_negative_graph G g h jt jt' pc dc pd aw _).mp fail)

/-- The same return test holds at every higher tail cap, even for
a return set Y which is not itself a marked level. -/
theorem sharp_actual_em_depth_cap (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hi : H i) (hj : H j)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (bi : V.mem b i) (bj : V.mem b j)
    (level : relativeLast V (sharpMarkedDefBase V A) b X) (Y : V.obj) :
    sharpEMDepthRows G X Y K O S ↔ sharpEMDepthRows G X Y W Q T := by
  obtain ⟨t,ht,it,jt⟩ := sharp_actual_em_receiver_above_two
    (fun _ u => (tail.ord _ u).1) (sharp_actual_em_receiver_cofinal og tail.blocks) f.1.1 g.1.1
  obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
  have xk := (sharp_actual_em_canonical_initial f.1.1 f.1.2 (ord_mem f.1.1 bi) (.inr bi) level).1
  have xw := (sharp_actual_em_canonical_initial g.1.1 g.1.2 (ord_mem g.1.1 bj) (.inr bj) level).1
  exact (sharp_actual_em_depth_rows_agree G f h it
    (sharp_actual_em_tail_closed og ag tail G hi ht it f h) xk Y).trans
    (sharp_actual_em_depth_rows_agree G g h jt
      (sharp_actual_em_tail_closed og ag tail G hj ht jt g h) xw Y).symm

/-- The smaller level reflects precisely when every input depth
has its returns below the smaller height. This uses the genuine internal
prefix bound even for externally ill-founded codes. -/
theorem sharp_actual_em_depth_all (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    sharpEMNegativeClosed G K W Q T ↔ ∀ c Y, V.mem c i →
      relativeLast V (sharpMarkedDefBase V A) c Y → sharpEMDepthRows G Y K W Q T := by
  constructor
  · intro h c Y ci cy p d a y pc dc pd am fail
    have yk := (sharp_actual_em_canonical_initial f.1.1 f.1.2 (ord_mem f.1.1 ci) (.inr ci) cy).1
    exact h _ _ _ _ pc dc pd (sharp_em_map_widen am yk) fail
  intro h p d a y pc dc pd am fail
  obtain ⟨c,Y,r,ci,cy,rm,bad⟩ := sharp_actual_em_failure_shrink G f g ij lim dc am fail
  exact h _ _ ci cy _ _ _ _ pc dc pd rm bad

end IU13B2.Dyadic.InternalTree.Loom
