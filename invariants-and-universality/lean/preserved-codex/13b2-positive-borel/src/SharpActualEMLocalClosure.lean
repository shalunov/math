import SharpActualEMRangeTransfer
import SharpActualEMReflectingRow
import SharpActualEMTrim
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}


/-- Every least failure evaluated at a realizing level returns to
the named earlier carrier, for *all* internal assignments into it.
No membership in the supplied forcing tail is required at i or u. -/
theorem SharpEMRealizationTest.local_closed (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A u U Z B F T) :
    sharpEMNegativeClosed G K U Z T := by
  intro p d a y pc dc pd am fail
  obtain ⟨n,bound⟩ := sharp_actual_em_body_bound G dc
  obtain ⟨c,cc,reflect⟩ := q.reflecting_row G dc bound.1
  obtain ⟨j,t,X,_,hj,ht,high⟩ := q.high
  obtain ⟨_,_,_,_,h⟩ := high.cut
  obtain ⟨R,_,_,_,_,r⟩ := sharp_actual_em_cut_at A hj.1
  have jt := high.height.2.1
  have rj := sharp_actual_em_order_last r.1.2
  have ki := sharp_actual_em_order_last f.1.2
  have cl := sharp_actual_em_adherent_return G q.facts.bound q.facts.mark q.tail
    (.inr hj) (.inr ht) r h jt
  have ar := (sharp_actual_em_history_mark q.facts.mark hj.1 high.height.1 rj).2.1
  have rx := sharp_actual_em_cut_sub r h jt
  have ku := sharp_actual_em_cut_sub f g low.height.2.1
  have test := q.range_transfer G low high ki rj g h bound.1 c cc
  have all := test.mpr (by
    intro b bm row
    rw [reflect _ _ _ _ _ _ _ _ _ high rj h bm row.2.1 row.2.2.1]
    intro inside z zx
    obtain ⟨l,lm,same⟩ := sharp_actual_em_range_trim bound.1 bm ar row.1
    have lx := sharp_em_map_widen lm rx
    have copy := bound.2 _ _ _ _ _ _ _ h.2 bm lx same
    apply Classical.byContradiction
    intro no
    obtain ⟨w,bad⟩ := sharp_actual_em_least_failure G h dc lx
      ⟨z,zx,fun yes => no ((copy z zx).mpr yes)⟩
    exact bad.2.1 ((copy w bad.1).mp (inside w (cl p d l w pc dc pd lm bad))))
  obtain ⟨b,bm,row,same⟩ := sharp_actual_em_range_pad bound.1 am ku
    low.height.2.2.1 low.height.2.2.2.1
  have copy := bound.2 _ _ _ _ _ _ _ g.2 (sharp_em_map_widen am ku) bm same
  have yes := (reflect _ _ _ _ _ _ _ _ _ low ki g bm row.2.1 row.2.2.1).mp (all b bm row)
  apply Classical.byContradiction
  intro out
  have inside := sharp_actual_em_all_inside f g low.height.2.1 fail out
  exact fail.2.1 ((copy _ fail.1).mpr (yes (fun z zk =>
    (copy _ (ku _ zk)).mp (inside _ zk)) y fail.1))

theorem SharpEMRealizationTest.local_truth (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A u U Z B F T) :
    ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a) :=
  (sharp_actual_em_negative_closed_iff G f g low.height.2.1).mp (q.local_closed G low f g)

end IU13B2.Dyadic.InternalTree.Loom
