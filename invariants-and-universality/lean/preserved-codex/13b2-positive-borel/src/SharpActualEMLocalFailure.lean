import SharpActualEMLocalClosure
import SharpActualEMLevelTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}
variable {p y m W Q D E' T' : V.obj}


/-- Whenever the original selector is defined at v and the observed
prefix is fixed, the selector at i is also defined. No assumption on
the type of trial or on the polarity of the body enters this proof. -/
theorem SharpEMRealizationTest.fixed_local_failure
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (G : SharpEMDecoder V)
    (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega K) (bound : sharpEMBodyBound V d m)
    (fixed : sharpEMFixedPart V A γ a m) (fail : sharpEMLeastFailure V W Q T d a y) :
    ∃ x, sharpEMLeastFailure V K O S d a x := by
  obtain ⟨_,gi,iv,_⟩ := q.ord iy
  have ki := sharp_actual_em_order_last f.1.2
  have ak := (sharp_actual_em_history_mark q.facts.mark f.1.1 gi ki).2.1
  obtain ⟨b,bm,same,pad⟩ := sharp_actual_em_pad_fixed am ak bound.1 fixed
  obtain ⟨n,pre,read⟩ := q.level_transfer G dc
  obtain ⟨u,U,_,low⟩ := q.realizes _ iy
  obtain ⟨_,_,_,_,l⟩ := low.cut
  obtain ⟨j,t,X,vj,hj,ht,high⟩ := q.high
  obtain ⟨_,_,_,_,h⟩ := high.cut
  obtain ⟨R,_,_,_,_,r⟩ := sharp_actual_em_cut_at A hj.1
  have vt := h.1.1.1 _ high.height.2.1 _ vj
  have kw := sharp_actual_em_cut_sub f g iv
  have wr := sharp_actual_em_cut_sub g r vj
  have wx := sharp_actual_em_cut_sub g h vt
  have ku := sharp_actual_em_cut_sub f l low.height.2.1
  have bw := sharp_em_map_widen bm kw
  have eq := read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ low high ki
    (sharp_actual_em_order_last r.1.2) l h (sharp_em_map_widen bm ku)
    (sharp_em_map_widen bw wx) (pad _ pre.1)
  have cl := sharp_actual_em_adherent_return G q.facts.bound q.facts.mark q.tail
    (.inl q.hv) (.inr ht) g h vt
  have no := ((bound.failure g.2 (sharp_em_map_widen am kw) bw same).mp fail).2.1
  have test := sharp_actual_em_escape_instance G g h vt cl dc bw fail.1
  apply (sharp_actual_em_negative_domain G f pc dc pd am).mpr
  intro sat
  have yes := (sharp_actual_em_quantifier_clause G f.2 pc dc pd am).mp sat
  apply no
  apply test.mpr
  apply eq.mp _ y (wr _ fail.1)
  intro x xk
  have inst := (bound.2 _ _ _ _ _ _ _ f.2 am bm same x xk).mp (yes x xk)
  exact (sharp_actual_em_escape_instance G f l low.height.2.1 (q.local_closed G low f l)
    dc bm xk).mp inst

end IU13B2.Dyadic.InternalTree.Loom
