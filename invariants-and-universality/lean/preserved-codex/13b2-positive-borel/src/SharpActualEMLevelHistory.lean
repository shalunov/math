import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 56000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
-- Transitive history clauses from preserved SharpActualCollapseHistoryRead.
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {Step : V.obj → V.obj → Prop}

private theorem sharp_graph_fields_transitive (tr : ∀ x y, I x → V.mem y x → I y)
    {F x y : V.obj} (fc : I F) (h : V.atPair F x y) : I x ∧ I y := by
  have t := tr _ _ fc h
  have f : I (V.singleton x) := tr _ _ t ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have g : I (V.pair x y) := tr _ _ t ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tr _ _ f ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ _ g ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

private theorem sharp_history_rule_transitive (tr : ∀ x y, I x → V.mem y x → I y)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) (a F x k : Nat)
    (step : ∀ b y, I b → I y →
      (sharpClassSat V.mem I (push y (push b s)) (sharpFNewSuccAt 0 (x+2) (k+2)) ↔ Step y (s x))) :
    sharpClassSat V.mem I s (sharpFNewHistoryRule a F x k) ↔
      relativeHistoryRule V Step (s a) (s F) (s x) := by
  let T := sharpClassSat V.mem I
  have suc (b : V.obj) (bc : I b) :
      T (push b s) (sharpBSucc (a+1) 0).compile ↔ s a = V.succ b :=
    ((sharpBSucc (a+1) 0).absolute I tr _ (sharp_inner_env_push sc bc)).trans
      (sharp_bsucc_sat _ _ _)
  have p (b y : V.obj) (bc : I b) (yc : I y) :
      T (push y (push b s)) (sharpBAtPair (F+2) 1 0).compile ↔ V.atPair (s F) b y :=
    ((sharpBAtPair (F+2) 1 0).absolute I tr _
      (sharp_inner_env_push (sharp_inner_env_push sc bc) yc)).trans (sharp_bat_pair_sat _ _ _ _)
  have q (b y : V.obj) (bc : I b) (yc : I y) :
      T (push y (push b s)) (sharpBSucc (a+2) 1).compile ↔ s a = V.succ b :=
    ((sharpBSucc (a+2) 1).absolute I tr _
      (sharp_inner_env_push (sharp_inner_env_push sc bc) yc)).trans (sharp_bsucc_sat _ _ _)
  unfold sharpFNewHistoryRule relativeHistoryRule
  rw [sharp_sat_and_class]
  refine and_congr ?_ ?_
  · change (∀ b, I b → ∀ y, I y → V.mem b (s a) → T (push y (push b s)) _ →
        T (push y (push b s)) _ → T (push y (push b s)) _) ↔ _
    exact ⟨fun h b y ba eq byF => by
      obtain ⟨bc,yc⟩ := sharp_graph_fields_transitive tr (sc F) byF
      exact (step b y bc yc).mp (h b bc y yc ba ((q b y bc yc).mpr eq) ((p b y bc yc).mpr byF)),
      fun h b bc y yc ba eq byF => (step b y bc yc).mpr
        (h b y ba ((q b y bc yc).mp eq) ((p b y bc yc).mp byF))⟩
  · have isSucc :
        T s (sharpFEx (sharpFAnd (.mem 0 (a+1)) (sharpBSucc (a+1) 0).compile)) ↔
          ∃ b, V.mem b (s a) ∧ s a = V.succ b := by
      rw [show T = sharpClassSat V.mem I from rfl, sharp_sat_exist_class]
      exact ⟨fun ⟨b,bc,h⟩ => by
        rw [sharp_sat_and_class] at h
        have hr := (suc b bc).mp h.2
        exact ⟨b,h.1,hr⟩,
        fun ⟨b,ba,h⟩ => by
          have bc := tr _ _ (sc a) ba
          exact ⟨b,bc,(sharp_sat_and_class _ _ _ _ _).mpr ⟨ba,(suc b bc).mpr h⟩⟩⟩
    have cv (u : V.obj) (uc : I u) :
        T (push u s) (sharpFEx (sharpFEx (sharpFAnd (.mem 1 (a+3))
          (sharpFAnd (sharpBAtPair (F+3) 1 0).compile (.mem 2 0))))) ↔
          ∃ b y, V.mem b (s a) ∧ V.atPair (s F) b y ∧ V.mem u y := by
      simp only [T,sharp_sat_exist_class,sharp_sat_and_class]
      have rd (b y : V.obj) (bc : I b) (yc : I y) :
          T (push y (push b (push u s))) (sharpBAtPair (F+3) 1 0).compile ↔ V.atPair (s F) b y :=
        ((sharpBAtPair (F+3) 1 0).absolute I tr _
          (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc uc) bc) yc)).trans
          (sharp_bat_pair_sat _ _ _ _)
      exact ⟨fun ⟨b,bc,y,yc,ba,j,uy⟩ => ⟨b,y,ba,(rd b y bc yc).mp j,uy⟩,
        fun ⟨b,y,ba,j,uy⟩ => by
          obtain ⟨bc,yc⟩ := sharp_graph_fields_transitive tr (sc F) j
          exact ⟨b,bc,y,yc,ba,(rd b y bc yc).mpr j,uy⟩⟩
    have lim :
        T s (.all (sharpFIff (.mem 0 (x+1))
          (sharpFEx (sharpFEx (sharpFAnd (.mem 1 (a+3))
            (sharpFAnd (sharpBAtPair (F+3) 1 0).compile (.mem 2 0))))))) ↔
        ∀ u, V.mem u (s x) ↔ ∃ b y, V.mem b (s a) ∧ V.atPair (s F) b y ∧ V.mem u y := by
      change (∀ u, I u → T (push u s) (sharpFIff (.mem 0 (x+1)) _)) ↔ _
      exact ⟨fun h u => ⟨fun ux => by
        have uc := tr _ _ (sc x) ux
        exact (cv u uc).mp (((sharp_class_iff _ _ _ _ _).mp (h u uc)).mp ux),
        fun v => by
          obtain ⟨b,y,ba,j,uy⟩ := v
          have uc := tr _ _ (sharp_graph_fields_transitive tr (sc F) j).2 uy
          exact ((sharp_class_iff _ _ _ _ _).mp (h u uc)).mpr ((cv u uc).mpr ⟨b,y,ba,j,uy⟩)⟩,
        fun h u uc => (sharp_class_iff _ _ _ _ _).mpr ((h u).trans (cv u uc).symm)⟩
    change ((¬ T s _) → T s _) ↔ _
    exact imp_congr (not_congr isSucc) lim


/-- Actual history interpretation in a bounded transitive collapse.
No closure under all ordinals or under ambient power sets is assumed. -/
theorem sharp_bounded_collapse_history_absolute
    (tr : ∀ x y, I x → V.mem y x → I y)
    (succClosed : ∀ a, I a → I (V.succ a))
    (unionClosed : ∀ a, I a → I (V.sUnion a))
    (s : Nat → V.obj) (sc : ∀ n, I (s n))
    (step : ∀ d W a z b y, I y → I z →
      (sharpClassSat V.mem I (push y (push b (push z (push a (push W (push d s))))))
        (sharpFNewSuccAt 0 2 8) ↔ Step y z)) :
    sharpClassSat V.mem I s sharpFNewHistory ↔ relativeHistory V Step (s 1) (s 0) := by
  let T := sharpClassSat V.mem I
  let u (d W : V.obj) := push W (push d s)
  have one (d W : V.obj) (dc : I d) (wc : I W) :
      T (u d W) (sharpFAnd (sharpBSucc 1 3).compile
        (sharpFAnd (sharpBMap 2 1 0).compile
          (.all (.all (.imp (sharpBAtPair 4 1 0).compile (sharpFNewHistoryRule 1 4 0 6)))))) ↔
      d = V.succ (s 1) ∧ V.Map (s 0) d W ∧
        ∀ a z, V.atPair (s 0) a z → relativeHistoryRule V Step a (s 0) z := by
    have uc := sharp_inner_env_push (sharp_inner_env_push sc dc) wc
    change _ ↔ _
    have hs : T (u d W) (sharpBSucc 1 3).compile ↔ d = V.succ (s 1) :=
      ((sharpBSucc 1 3).absolute I tr _ uc).trans (sharp_bsucc_sat _ _ _)
    have hm : T (u d W) (sharpBMap 2 1 0).compile ↔ V.Map (s 0) d W :=
      ((sharpBMap 2 1 0).absolute I tr _ uc).trans (sharp_bmap_sat _ _ _ _)
    have rules :
        T (u d W) (.all (.all (.imp (sharpBAtPair 4 1 0).compile (sharpFNewHistoryRule 1 4 0 6)))) ↔
        ∀ a z, V.atPair (s 0) a z → relativeHistoryRule V Step a (s 0) z := by
      let v (a z : V.obj) := push z (push a (u d W))
      have pair (a z : V.obj) (ac : I a) (zc : I z) :
          T (v a z) (sharpBAtPair 4 1 0).compile ↔ V.atPair (s 0) a z :=
        ((sharpBAtPair 4 1 0).absolute I tr _
          (sharp_inner_env_push (sharp_inner_env_push uc ac) zc)).trans (sharp_bat_pair_sat _ _ _ _)
      have iffRule (a z : V.obj) (ac : I a) (zc : I z) :
          T (v a z) (sharpFNewHistoryRule 1 4 0 6) ↔ relativeHistoryRule V Step a (s 0) z :=
        sharp_history_rule_transitive tr _ (sharp_inner_env_push (sharp_inner_env_push uc ac) zc) _ _ _ _
          (fun b y _ yc => step d W a z b y yc zc)
      change (∀ a, I a → ∀ z, I z → T (v a z) _ → T (v a z) _) ↔ _
      exact ⟨fun h a z az => by
        obtain ⟨ac,zc⟩ := sharp_graph_fields_transitive tr (sc 0) az
        exact (iffRule a z ac zc).mp (h a ac z zc ((pair a z ac zc).mpr az)),
        fun h a ac z zc az => (iffRule a z ac zc).mpr (h a z ((pair a z ac zc).mp az))⟩
    simp only [T,sharp_sat_and_class]
    exact and_congr hs (and_congr hm rules)
  unfold sharpFNewHistory relativeHistory
  simp only [sharp_sat_exist_class]
  refine ⟨fun ⟨d,dc,W,wc,h⟩ => ⟨d,W,(one d W dc wc).mp h⟩,?_⟩
  rintro ⟨_,W,rfl,map,rule⟩
  let F := s 0
  let d := V.succ (s 1)
  let W' := V.sUnion (V.sUnion F)
  have yRange (i y : V.obj) (e : V.atPair F i y) : V.mem y W' := by
    have yn : V.mem y (V.pair i y) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
    have mid : V.mem (V.pair i y) (V.sUnion F) := (V.laws.union_spec _ _).mpr
      ⟨V.ordered i y,e,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact (V.laws.union_spec _ _).mpr ⟨_,mid,yn⟩
  have dc := succClosed _ (sc 1)
  have wc := unionClosed _ (unionClosed _ (sc 0))
  exact ⟨d,dc,W',wc,(one d W' dc wc).mpr ⟨rfl,
    ⟨map.1,fun i ir => ⟨yRange _ _ (map.2 _ ir).2,(map.2 _ ir).2⟩⟩,rule⟩⟩



variable {C : V.obj → Prop} {A T : V.obj}

-- Adapted from SharpActualEMHistoryRead. The step is the same
-- sharpEMReadStep as in SharpActualEMInnerReader.
/-- Decode the history graph independently of the meaning of its
successor instruction. No assumption on the height of C is involved. -/
theorem sharp_actual_em_history_decode
    (tr : ∀ x y, C x → V.mem y x → C y)
    (su : ∀ x, C x → C (V.succ x)) (un : ∀ x, C x → C (V.sUnion x))
    (w : Nat → V.obj) (wc : ∀ n, C (w n))
    {a F : V.obj} (ac : C a) (fc : C F) :
    sharpClassSat V.mem C (push F (push a w)) sharpFNewHistory ↔
      relativeHistory V (sharpEMReadStep V C w) a F := by
  let s := push F (push a w)
  apply sharp_bounded_collapse_history_absolute tr su un s
    (sharp_inner_env_push (sharp_inner_env_push wc ac) fc)
  intro d W i z b y _ _
  let t := push y (push b (push z (push i (push W (push d s)))))
  have slots : t ∘ sharpNewStepIndices 0 2 8 = push z (push y w) := by
    funext n
    rcases n with _|_|n <;> rfl
  unfold sharpFNewSuccAt sharpEMReadStep
  exact (sharp_class_rename V.mem C _ _ t).trans (by rw [slots])

theorem sharp_actual_em_graph_value
    (tr : ∀ x y, C x → V.mem y x → C y)
    {F i y : V.obj} (fc : C F) (e : V.atPair F i y) : C y := by
  have p : C (V.pair i y) :=
    tr _ _ (tr _ _ fc e) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ _ p ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

/-- Only successor values on the graph are compared. This implication
can be used with a one-way soundness result for the collapse parser. -/
theorem sharp_actual_em_history_map
    (tr : ∀ x y, C x → V.mem y x → C y)
    {a F : V.obj} (fc : C F) {P Q : V.obj → V.obj → Prop}
    (step : ∀ y z, C y → C z → P y z → Q y z)
    (h : relativeHistory V P a F) : relativeHistory V Q a F := by
  obtain ⟨d,W,eq,m,r⟩ := h
  refine ⟨d,W,eq,m,fun i z iz => ⟨?_,(r _ _ iz).2⟩⟩
  intro j y ji succ' jy
  exact step _ _ (sharp_actual_em_graph_value tr fc jy)
    (sharp_actual_em_graph_value tr fc iz) ((r _ _ iz).1 j y ji succ' jy)

def sharpEMSuccessorSentence : Formula := .all (sharpFEx (sharpBSucc 0 1).compile)

def sharpEMUnionTest : SharpBoundedFormula :=
  (SharpBoundedFormula.allMem 0 (.someMem 2 (.mem 1 0))).and
    (.allMem 1 (.allMem 0 (.mem 0 2)))

def sharpEMUnionSentence : Formula := .all (sharpFEx sharpEMUnionTest.compile)

def sharpEMHistorySentence : Formula :=
  .all (.imp sharpBoundedOrd (sharpFEx sharpFNewHistory))

def sharpEMConstructibleSentence : Formula := .all sharpFActualNewL

theorem sharp_actual_em_union_test (w : Nat → V.obj) (a b : V.obj) :
    sharpEMUnionTest.sat V (push b (push a w)) ↔ b = V.sUnion a := by
  unfold sharpEMUnionTest
  rw [SharpBoundedFormula.sat_and]
  let s := push b (push a w)
  change ((∀ x, V.mem x b →
    (SharpBoundedFormula.someMem 2 (.mem 1 0)).sat V (push x s)) ∧
    (∀ y, V.mem y a → ∀ x, V.mem x y → V.mem x b)) ↔ _
  constructor
  · rintro ⟨h,k⟩
    apply V.laws.ext
    intro x
    rw [V.laws.union_spec]
    exact ⟨fun xb => (SharpBoundedFormula.sat_someMem _ _ _).mp (h x xb),
      fun ⟨y,ya,xy⟩ => k y ya x xy⟩
  · intro e
    exact ⟨fun x xb => (SharpBoundedFormula.sat_someMem _ _ _).mpr
      ((V.laws.union_spec _ _).mp (e ▸ xb)),fun y ya x xy =>
        e.symm ▸ (V.laws.union_spec _ _).mpr ⟨y,ya,xy⟩⟩

theorem sharp_actual_em_successor_sentence
    (tr : ∀ x y, C x → V.mem y x → C y)
    (w : Nat → V.obj) (wc : ∀ n, C (w n)) :
    sharpClassSat V.mem C w sharpEMSuccessorSentence ↔ ∀ a, C a → C (V.succ a) := by
  change (∀ a, C a → sharpClassSat V.mem C (push a w)
    (sharpFEx (sharpBSucc 0 1).compile)) ↔ _
  refine forall_congr' fun a => imp_congr_right fun ac => ?_
  rw [sharp_sat_exist_class]
  have read (b : V.obj) (bc : C b) :
      sharpClassSat V.mem C (push b (push a w)) (sharpBSucc 0 1).compile ↔ b = V.succ a :=
    ((sharpBSucc 0 1).absolute C tr _ (sharp_inner_env_push (sharp_inner_env_push wc ac) bc)).trans
      (sharp_bsucc_sat _ _ _)
  exact ⟨fun ⟨b,bc,h⟩ => (read b bc).mp h ▸ bc,fun c => ⟨_,c,(read _ c).mpr rfl⟩⟩

theorem sharp_actual_em_union_sentence
    (tr : ∀ x y, C x → V.mem y x → C y)
    (w : Nat → V.obj) (wc : ∀ n, C (w n)) :
    sharpClassSat V.mem C w sharpEMUnionSentence ↔ ∀ a, C a → C (V.sUnion a) := by
  change (∀ a, C a → sharpClassSat V.mem C (push a w)
    (sharpFEx sharpEMUnionTest.compile)) ↔ _
  refine forall_congr' fun a => imp_congr_right fun ac => ?_
  rw [sharp_sat_exist_class]
  have read (b : V.obj) (bc : C b) :
      sharpClassSat V.mem C (push b (push a w)) sharpEMUnionTest.compile ↔ b = V.sUnion a :=
    (sharpEMUnionTest.absolute C tr _ (sharp_inner_env_push (sharp_inner_env_push wc ac) bc)).trans
      (sharp_actual_em_union_test w a b)
  exact ⟨fun ⟨b,bc,h⟩ => (read b bc).mp h ▸ bc,fun c => ⟨_,c,(read _ c).mpr rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
