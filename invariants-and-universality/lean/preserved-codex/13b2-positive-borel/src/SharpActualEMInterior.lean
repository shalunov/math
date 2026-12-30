import SharpActualEMWindowPrefix
import SharpActualEMWindowReads
import SharpActualEMWindowTuples
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P J : V.obj → Prop}
  {A γ b r L Y Z i F a : V.obj}

/-- Real tuples and assignments at a prescribed position. Their internal
graphs include the changed value and every later value. They are fixed
before choosing a decoder or testing any root. -/
def sharpEMInterior (V : ZFCModel.{0}) (A : V.obj) (P J : V.obj → Prop)
    (j n k U O S : V.obj) : Prop :=
  ∃ u s t g h, P u ∧ J u ∧ V.mem u j ∧
    sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n s ∧
    sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n t ∧
    V.mem (V.app t k) (V.app s k) ∧
    (∀ q, V.mem q n → q ≠ k → V.app s q = V.app t q) ∧
    V.Map g V.omega U ∧ V.Map h V.omega U ∧
    (∀ l, V.mem l V.omega → sharpEMFrameVaries V A u n s t (V.app g l) (V.app h l)) ∧
    (∀ l, V.mem l n → ¬ V.mem l k → V.app g l = V.app s l ∧ V.app h l = V.app t l) ∧
    (∀ l, V.mem l n → V.mem k l → V.app s l ∈ sharpEMObserved V n n s t k g h) ∧
    ∀ G : SharpEMDecoder V, ∀ p q, V.mem p G.C → V.mem q G.C → V.atPair G.Bdy p q →
      ((∃ v, sharpEMLeastFailure V U O S q g v) ↔ ∃ v, sharpEMLeastFailure V U O S q h v)

/-- One size threshold is fixed before the witness. Every comparison
above this size works for every internally finite length and position,
simultaneously at every cap on the chosen receiving block. -/
theorem sharp_actual_em_interior_bound (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ) :
    ∃ L, ∀ (P : V.obj → Prop) b r Y Z i F a,
      SharpEMJointWindow V A P J b V.omega r L Y Z i F a →
      ∀ l, V.mem l r → ∀ U O C E S, sharpEMCutFrame V A (V.app F l) U O C E S →
      ∀ n k, V.mem n V.omega → V.mem k n →
        sharpEMInterior V A P J (V.app F l) n k U O S := by
  obtain ⟨L,enum⟩ := sharp_actual_em_window_enumerate V
  refine ⟨L,?_⟩
  intro P b r Y Z i F a win l lr U O C E S f n k nw kn
  obtain ⟨Q,v,_⟩ := win.restrict (V.omega_ord.1 _ nw)
  obtain ⟨jj,_,ij⟩ := v.caps _ lr
  obtain ⟨oj,gj⟩ := tail.ord _ jj
  have oi := ord_mem oj ij
  obtain ⟨_,au,ju,_⟩ := sharp_actual_em_history_mark ag oj gj (sharp_actual_em_order_last f.1.2)
  obtain ⟨M,mm,inc⟩ := enum Y i oi (fun _ h => (v.moving _ h).2.2.2) v.large n nw
  obtain ⟨u,s,t,pu,hu,uj,ls,lt,sy,ty,down,same,fixed⟩ :=
    v.tuples nw kn oi oj ij ju M mm inc
  obtain ⟨g,h,gm,hm,mv,read,cover⟩ := v.reads nw kn jj ij au ls lt sy ty same fixed
  refine ⟨u,s,t,g,h,pu,hu,uj,ls,lt,down,same,gm,hm,mv,read,?_,fun G =>
    v.domain G f gm hm cover⟩
  intro q qn kq
  have nq : ¬ V.mem q k :=
    fun qk => IU16410.not_self V _ ((ord_mem (ord_mem V.omega_ord nw) kn).1 _ qk _ kq)
  exact ⟨q,q,qn,qn,kq,(read _ qn nq).1,(read _ qn nq).2,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
