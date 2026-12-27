import ReducibleTape16410

/-! Transport canonical base membership through depth changes.
The public value-only sweep projections do not retain this invariant.
Here the invariant is enforced by separation on the actual state box. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option maxRecDepth 20000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def Canonical (M : ZFCModel.{0}) (B flags n r : M.obj) : Prop :=
  ∀ i, M.mem i n → (M.app flags i = M.empty ↔ M.mem (M.app r i) B)

theorem flagged_box {n flags : M.obj} (N A B : M.obj) (F : M.Map flags n M.two) :
    ∃ Box,
      (∀ l r p q v, M.Map l n A → M.Map r n A → M.Map p (M.succ n) A →
        M.Map q (M.succ n) A → M.Map v N B → Canonical M B flags n r →
        M.mem (PackState M l r p q v) Box) ∧
      ∀ s l r p q v, M.mem s Box → RawPackState M s l r p q v → M.Map r n A → Canonical M B flags n r := by
  obtain ⟨S,c⟩ := sweep_state_box M n N A B
  obtain ⟨Box,read⟩ := M.cut S (push n (push flags (push B (M.env M.empty))))
    (fun z => ∃ l r p q v, RawPackState M (z 0) l r p q v ∧ RawSimpleFlags M (z 1) (z 2) r (z 3) (z 4))
    (by repeat first | apply dRawPackState | apply dRawSimpleFlags | apply D.both | apply D.some)
  change ∀ s, M.mem s Box ↔ M.mem s S ∧
    ∃ l r p q v, RawPackState M s l r p q v ∧ RawSimpleFlags M n flags r B M.empty at read
  refine ⟨Box,fun l r p q v a b d e f h => (read _).mpr
    ⟨c _ _ _ _ _ a b d e f,l,r,p,q,v,raw_pack_state_iff.mpr rfl,(raw_simple_flags_iff F b).mpr h⟩,?_⟩
  intro s l r p q v hs eq R
  obtain ⟨_,_,_,_,_,_,e,h⟩ := (read s).mp hs
  have same := (pack_state_inj ((raw_pack_state_iff.mp e).symm.trans (raw_pack_state_iff.mp eq))).2.1
  exact (raw_simple_flags_iff F R).mp (same ▸ h)

theorem serial_end {count initial Box Good : M.obj}
    (hw : M.mem count M.omega) (mem : M.mem initial Box) (first : M.atPair Good M.empty initial)
    (serial : ∀ i s, M.mem i count → M.mem s Box → M.atPair Good i s →
      ∃ t, M.mem t Box ∧ M.atPair Good (M.succ i) t) :
    ∃ s, M.mem s Box ∧ M.atPair Good count s := by
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ count) → ∃ s, M.mem s Box ∧ M.atPair Good i s := by
    refine M.induct (push Box (push Good (M.env (M.succ count))))
      (fun e => M.mem (e 0) (e 3) → ∃ s, M.mem s (e 1) ∧ M.atPair (e 2) (e 0) s)
      (by sets16410) (fun _ => ⟨initial,mem,first⟩) ?_
    intro i _ ih h
    have ii := insertion_predecessor_row hw h
    obtain ⟨s,a,b⟩ := ih ((M.mem_succ _ _).mpr (.inl ii))
    exact serial i s ii a b
  exact all _ hw ((M.mem_succ _ _).mpr (.inr rfl))

/- Strengthen the endpoint construction of DouchaSlimStateMove16410
by using the same actual patch in patch_original_zero_base. -/
theorem flagged_move {B L R U : GroupCode M}
    {k f g d e n flags costs N space parent depth paths lo hi x y l r p q val node cut a : M.obj}
    (IB : LiteralInclusion B U k) (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (baseL : M.sub B.carrier L.carrier) (baseR : M.sub B.carrier R.carrier)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (tn : M.mem node N)
    (cost : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (canonical : Canonical M B.carrier flags n r)
    (valid : M.mem cut n) (notZero : cut ≠ M.empty)
    (dir : (cut = M.app hi node ∧ a = M.app val node) ∨
           (cut = M.app lo node ∧ a = B.inverse (M.app val node))) :
    ∃ l' r' p' q' val', SlimStepState M B L R U d e n flags costs
      N space parent depth paths lo hi x y l' r' p' q' val' ∧
      Canonical M B.carrier flags n r' ∧ NodeValueReadback M B N lo hi val cut a val' ∧ M.app val' node = B.id := by
  have vB := (cost.tree.valueMap.2 _ tn).1
  have aB : M.mem a B.carrier :=
    dir.elim (fun eq => eq.2.symm ▸ vB) (fun eq => eq.2.symm ▸ inverse_mem B vB)
  obtain ⟨i,_,eq⟩ := (M.pred cut (M.omega_ord.1 _ hn _ valid)).resolve_left notZero
  have jN : M.mem (M.succ i) n := eq ▸ valid
  obtain ⟨l',p',LP⟩ := right_word_patch U hn jN (IB.sub _ aB) cost.leftWord cost.leftScan
  obtain ⟨r',q',RP⟩ := right_word_patch U hn jN (IB.sub _ aB) cost.rightWord cost.rightScan
  obtain ⟨val',T',read⟩ := right_transfer_value_map B IB.embed IB.read aB jN cost.tree cost.rightScan RP
  have onCut : NodeValueReadback M B N lo hi val cut a val' := eq.symm ▸ read
  have newBalance := patch_eval_local_law IB IL IR aB (baseL _ aB) (baseR _ aB)
    hn cost.rightWord cost.tree RP cost.balance
  have newPair := patch_multipliable_tape IL IR DL DR (baseL _ aB) (baseR _ aB)
    cost.leftWord cost.rightWord LP RP cost.paired
  refine ⟨l',r',p',q',val',⟨LP.word,RP.word,LP.newScan,RP.newScan,T',newBalance,newPair,
    LP.final.trans cost.leftValue,RP.final.trans cost.rightValue⟩,
    patch_original_zero_base IB aB cost.rightWord RP canonical,onCut,?_⟩
  rcases dir with ⟨ce,ae⟩|⟨ce,ae⟩
  · exact (onCut.right node tn ce.symm).trans
      ((congrArg (fun c => B.prod (M.app val node) (B.inverse c)) ae).trans (B.inv_law _ vB).2)
  · exact (onCut.left node tn ce.symm).trans
      ((congrArg (fun c => B.prod c (M.app val node)) ae).trans (B.inv_law _ vB).1)

end IU16410.DouchaMixed

