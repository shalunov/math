import SharpActualEMInnerLevel
import SharpActualEMInnerPairSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A K U W i j C E S D F T X : V.obj} {v : Nat → V.obj}

def sharpEMInnerTruthSyntax : Formula :=
  sharpFEx (sharpFEx (sharpFAnd sharpBNewStock
    (sharpFAnd sharpBNewSupport.compile (sharpFAnd sharpBNewEquations.compile (.mem 2 0)))))

def sharpEMInnerBit (V : ZFCModel.{0}) (A : V.obj) (v : Nat → V.obj) (U c a : V.obj) :=
  sharpClassSat V.mem (sharpLiteralConstructible V A)
    (push (V.ordered c a) (push U v)) sharpEMInnerTruthSyntax

theorem sharp_actual_em_inner_bit (vc : ∀ n, sharpLiteralConstructible V A (v n))
    (uc : sharpLiteralConstructible V A U) (J : SharpTruthFrame V U A)
    (h : SharpEMFrameAt V (sharpLiteralConstructible V A) v U A J)
    (ec : sharpLiteralConstructible V A J.E) (sc : sharpLiteralConstructible V A J.S)
    {c a : V.obj} (cc : V.mem c (v 0)) (ac : sharpLiteralConstructible V A a) :
    sharpEMInnerBit V A v U c a ↔ V.atPair J.S c a := by
  have Z := sharp_actual_em_inner_zf V A
  have oc := sharp_marked_ordered (Z.transitive _ _ (vc 0) cc) ac
  have ok : ∀ k, sharpLiteralConstructible V A (sharpNewDefParameters J (V.ordered c a) k) := by
    rw [h.params]
    exact sharp_inner_env_push (sharp_inner_env_push vc uc) oc
  unfold sharpEMInnerBit
  rw [← h.params]
  refine (sharp_actual_em_frame_read Z.transitive J h.root _ ok h.full (.mem 2 0)).trans ?_
  exact ⟨fun t => t.2.2,fun r => ⟨ec,sc,r⟩⟩

/-- The code representative and the inner representative of the
assignment are each reused at both cuts. -/
theorem sharp_actual_em_inner_slice (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) (kc : sharpLiteralConstructible V A K)
    (uc : sharpLiteralConstructible V A U) (wc : sharpLiteralConstructible V A W)
    (xc : sharpLiteralConstructible V A X) (xu : V.sub X U) (xw : V.sub X W)
    (nu : U ≠ V.empty) (nw : W ≠ V.empty)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T) :
    (∀ c a, V.mem c (v 0) → sharpLiteralConstructible V A a → V.Map a V.omega X →
      (sharpEMInnerBit V A v U c a ↔ sharpEMInnerBit V A v W c a)) ↔
    ∀ c a, V.mem c C → V.Map a V.omega X → (V.atPair S c a ↔ V.atPair T c a) := by
  obtain ⟨J,h,ec,sc⟩ := sharp_actual_em_old_frame G vc kc uc nu
  obtain ⟨L,r,pc,tc⟩ := sharp_actual_em_old_frame G vc kc wc nw
  have jc : J.C = v 0 := congrFun (h.params V.empty) 2
  have lc : L.C = v 0 := congrFun (r.params V.empty) 2
  have left := @sharp_actual_em_inner_bit V A U v vc uc J h ec sc
  have right := @sharp_actual_em_inner_bit V A W v vc wc L r pc tc
  constructor
  · intro ok c a cc am
    obtain ⟨R⟩ := sharp_actual_em_decoder V
    have dc : V.mem c R.C := sharp_actual_em_internal_frame_codes R f ▸ cc
    obtain ⟨d,b,dv,bw,cmp⟩ := sharp_actual_em_inner_compare_prefix G R dc
    obtain ⟨z,zc,zm,ag⟩ := (sharp_actual_em_inner_zf V A).padded xc bw am
    have zj := (h.full z).mpr ⟨zc,sharp_em_map_widen zm xu⟩
    have zl := (r.full z).mpr ⟨zc,sharp_em_map_widen zm xw⟩
    exact ((cmp U J h.root jc _ _ _ f).2 _ _ (sharp_em_map_widen am xu) zj ag).trans
      ((left dv zc).symm.trans ((ok _ _ dv zc zm).trans ((right dv zc).trans
        ((cmp W L r.root lc _ _ _ g).2 _ _ (sharp_em_map_widen am xw) zl ag).symm)))
  · intro ok c a cc ac am
    obtain ⟨cf,same⟩ := sharp_actual_em_inner_same G cc J h.root jc f
    obtain ⟨_,other⟩ := sharp_actual_em_inner_same G cc L r.root lc g
    exact (left cc ac).trans
      ((same _ ((h.full a).mpr ⟨ac,sharp_em_map_widen am xu⟩)).symm.trans
        ((ok c a cf am).trans ((other _ ((r.full a).mpr ⟨ac,sharp_em_map_widen am xw⟩)).trans
          (right cc ac).symm)))
end IU13B2.Dyadic.InternalTree.Loom
