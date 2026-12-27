import DouchaSimpleEdge16410

/-! The complete model-finite preservation sweep when each actual
residue component has an exterior row. This includes every balanced
non-singleton tree. The all-base singleton branch is separate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 69000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem execute_simple_rows {B L R U : GroupCode M}
    {k f g d e n flags costs Q N space parent depth paths lo hi x y l r p q val : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (F : M.Map flags n M.two) (C : M.Map costs n Q)
    (start : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (canonical : ∀ i, M.mem i n → (M.app flags i = M.empty ↔ M.mem (M.app r i) B.carrier))
    (marked : ∀ t, M.mem t N → ∀ a b,
      ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b →
        ∃ s, M.mem s b ∧ ¬M.mem s a ∧ M.app flags s ≠ M.empty) :
    ∃ active rights count ranks Box Good Keys Edge history l' r' p' q' val',
      SimpleRowPlan M n flags N depth paths lo hi active rights count ranks ∧
      M.Rel (M.succ count) Box Good (fun i state =>
        RawSimpleGood M B.carrier L.carrier R.carrier U.carrier U.mul U.id M.omega M.empty
          d e n (M.succ n) flags costs N space parent depth paths lo hi x y ranks val i state) ∧
      M.Product count Box Keys ∧
      M.Rel Keys Box Edge (RawSimpleAction M N n (M.succ n) U.mul U.inv B.inv ranks rights U.id) ∧
      SweepRun M Box Good Edge (PackState M l r p q val) count history ∧
      M.app history count = PackState M l' r' p' q' val' ∧
      SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l' r' p' q' val' ∧
      (∀ t, M.mem t N → M.app val' t = M.app val t) ∧
      (∀ i, M.mem i n → (M.app flags i = M.empty ↔ M.mem (M.app r' i) B.carrier)) ∧
      ∀ i, M.mem i n → M.mem (M.app r' i) B.carrier → M.app r' i = U.id := by
  obtain ⟨active,rights,count,ranks,P⟩ := simple_row_plan hn start.tree F
  have actSub : M.sub active n := fun j hj => ((P.actions j).mp hj).1
  obtain ⟨Box,box⟩ := sweep_state_box M n N U.carrier B.carrier
  obtain ⟨Good,G⟩ := simple_good_graph M Box count B.carrier L.carrier R.carrier U.carrier
    U.mul U.id d e n flags costs N space parent depth paths lo hi x y ranks val
  obtain ⟨Keys,Edge,K,E⟩ := simple_action_graph M Box count N n U.mul U.inv B.inv ranks rights U.id
  let init := PackState M l r p q val
  have initBox : M.mem init Box := box _ _ _ _ _ start.leftWord start.rightWord
    start.leftScan.map start.rightScan.map start.tree.valueMap
  have initGood := (G.2 M.empty init (collapse_zero_bound P.ordered.length) initBox).mpr
    ⟨l,r,p,q,val,raw_pack_state_iff.mpr rfl,(raw_slim_state_iff hn rfl F C IB.sub).mpr start,
      (raw_simple_flags_iff F start.rightWord).mpr canonical,
      fun j _ bad => (M.laws.empty_spec j bad).elim,fun _ _ _ h => h⟩
  have serial (i state : M.obj) (ic : M.mem i count) (st : M.mem state Box) (g' : M.atPair Good i state) :
      ∃ state', M.mem state' Box ∧ M.atPair Good (M.succ i) state' ∧ IndexedMove M Edge i state state' := by
    have iTop := (M.mem_succ _ _).mpr (.inl ic)
    have jTop := budget_succ_in_prefix P.ordered.length ic
    obtain ⟨l0,r0,p0,q0,v0,pack,raw,tag,done,values⟩ := (G.2 _ _ iTop st).mp g'
    have old := (raw_slim_state_iff hn rfl F C IB.sub).mp raw
    let row := M.app ranks i
    have live : M.mem row active := (P.ordered.map.2 _ ic).1
    obtain ⟨tnode,a,b,j,A⟩ := simple_action_has_adjacent hn old.tree old.balance.geometry marked P live
    have jres := A.component.every j A.here.1 A.here.2
    have kRes := A.component.every (M.succ j) A.after.1 A.after.2
    obtain ⟨rn,rZ⟩ := (P.actions row).mp live
    have rowBase := ((raw_simple_flags_iff F old.rightWord).mp tag row rn).mp rZ
    have Z := zero_residue_adjacent IB IL IR baseL baseR DL DR hn A.nodeIn old jres kRes
    obtain ⟨c,l1,r1,p1,q1,v1,cB,fresh,move,zero,choice⟩ :
      ∃ c l1 r1 p1 q1 v1, M.mem c B.carrier ∧
        SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l1 r1 p1 q1 v1 ∧
        ResidueTransfer M B U n j c l0 r0 p0 q0 v0 N l1 r1 p1 q1 v1 ∧ M.app r1 row = U.id ∧
        ((M.mem row rights ∧ row = j ∧ M.atPair r0 row c) ∨
          (¬M.mem row rights ∧ row = M.succ j ∧ ∃ u, M.atPair r0 row u ∧ M.atPair B.inv u c)) := by
      rcases A.chosen with ⟨right,rj⟩|⟨left,rj⟩
      · obtain ⟨l1,r1,p1,q1,v1,st',mv,z⟩ := Z.1 (rj ▸ rowBase)
        exact ⟨M.app r0 row,l1,r1,p1,q1,v1,rowBase,st',rj.symm ▸ mv,rj.symm ▸ z,
          .inl ⟨right,rj,(old.rightWord.2 _ rn).2⟩⟩
      · obtain ⟨l1,r1,p1,q1,v1,st',mv,z⟩ := Z.2 (rj ▸ rowBase)
        exact ⟨B.inverse (M.app r0 row),l1,r1,p1,q1,v1,inverse_mem B rowBase,st',rj.symm ▸ mv,rj.symm ▸ z,
          .inr ⟨left,rj,_,(old.rightWord.2 _ rn).2,(B.unary.2 _ rowBase).2⟩⟩
    have ic' : M.sub i count := M.omega_ord.2.1 _ P.ordered.length _ ic
    have jsub : M.sub (M.succ i) count := fun s hs =>
      ((M.mem_succ _ _).mp hs).elim (ic' _) (fun eq => eq.symm ▸ ic)
    have doneOld := (raw_row_done_iff old.rightWord P.ordered.map ic' actSub).mp done
    have doneNew : RawRowDone M r1 ranks U.id (M.succ i) := by
      apply (raw_row_done_iff fresh.rightWord P.ordered.map jsub actSub).mpr
      intro s hs
      rcases (M.mem_succ _ _).mp hs with earlier|eq
      · have sc := ic' _ earlier
        have sa := (P.ordered.map.2 _ sc).1
        have prior := (P.ordered.order s i sc ic).mp earlier
        have ds := A.avoidsEarlier _ sa prior
        exact (move.rightPatch.rest _ (actSub _ sa) ds.1 ds.2).trans (doneOld s earlier)
      · exact eq.symm ▸ zero
    have flagsNew := (raw_simple_flags_iff F fresh.rightWord).mpr (fun s sn =>
      (((raw_simple_flags_iff F old.rightWord).mp tag) s sn).trans (move.baseIff _ sn).symm)
    have valsNew := (raw_readback_iff start.tree.valueMap fresh.tree.valueMap).mpr (fun t ht =>
      (move.allNodeValues _ ht).trans ((raw_readback_iff start.tree.valueMap old.tree.valueMap).mp values t ht))
    let result := PackState M l1 r1 p1 q1 v1
    have rp : M.mem result Box := box _ _ _ _ _ fresh.leftWord fresh.rightWord
      fresh.leftScan.map fresh.rightScan.map fresh.tree.valueMap
    have goodResult := (G.2 _ _ jTop rp).mpr ⟨l1,r1,p1,q1,v1,raw_pack_state_iff.mpr rfl,
      (raw_slim_state_iff hn rfl F C IB.sub).mpr fresh,flagsNew,doneNew,valsNew⟩
    have cU := IB.sub _ cB
    obtain ⟨LP,LS⟩ := raw_residue_patches cU old.leftWord old.leftScan move.leftPatch
    obtain ⟨RP,RS⟩ := raw_residue_patches cU old.rightWord old.rightScan move.rightPatch
    have allVals := (raw_readback_iff old.tree.valueMap fresh.tree.valueMap).mpr move.allNodeValues
    have key := (K _).mpr ⟨i,state,ic,st,rfl⟩
    exact ⟨result,rp,goodResult,_,rfl,(E.2 _ _ key rp).mpr
      ⟨i,state,l0,r0,p0,q0,v0,l1,r1,p1,q1,v1,row,j,M.succ j,c,U.inverse c,rfl,pack,raw_pack_state_iff.mpr rfl,
        (P.ordered.map.2 _ ic).2,rfl,(U.unary.2 _ cU).2,choice,LP,RP,LS,RS,allVals,
        zero ▸ (fresh.rightWord.2 _ rn).2⟩⟩
  obtain ⟨history,run⟩ := internal_serial_sweep_run P.ordered.length initBox initGood serial
  have cTop : M.mem count (M.succ count) := (M.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨l',r',p',q',v',pack,raw,tag,done,values⟩ :=
    (G.2 _ _ cTop (run.map.2 _ cTop).1).mp (run.stays _ cTop)
  have result := (raw_slim_state_iff hn rfl F C IB.sub).mp raw
  have baseRead := (raw_simple_flags_iff F result.rightWord).mp tag
  have zeros := (raw_row_done_iff result.rightWord P.ordered.map (fun _ h => h) actSub).mp done
  refine ⟨active,rights,count,ranks,Box,Good,Keys,Edge,history,l',r',p',q',v',P,G,K,E,run,
    raw_pack_state_iff.mp pack,result,(raw_readback_iff start.tree.valueMap result.tree.valueMap).mp values,baseRead,?_⟩
  intro i ni bi
  obtain ⟨j,jc,eq⟩ := P.ordered.onto i ((P.actions i).mpr ⟨ni,(baseRead i ni).mpr bi⟩)
  exact eq ▸ zeros j jc

end IU16410.DouchaMixed
