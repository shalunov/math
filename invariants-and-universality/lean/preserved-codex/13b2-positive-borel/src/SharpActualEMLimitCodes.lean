import SharpActualEMFiniteStage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U F a b H Y P C : V.obj}

/-- Pairing and union at the original omega stage, using only earlier
stages of this history. No assumption of closure under infinite tails. -/
theorem sharp_actual_em_omega_stage (oa : V.Ordinal a)
    (hist : relativeHistory V (sharpMarkedDefBase V A) a F)
    (wa : V.mem V.omega a) (wh : V.atPair F V.omega H) :
    SharpEMFiniteOps V H ∧ V.sub V.omega H := by
  have stages := sharp_actual_em_history_stages oa hist
  have nat (i : V.obj) (io : V.mem i V.omega) : V.mem i (V.succ a) :=
    (V.mem_succ _ _).mpr (Or.inl (oa.1 _ wa _ io))
  have st (i X : V.obj) (io : V.mem i V.omega) (ix : V.atPair F i X) :=
    stages i (nat _ io) X ix
  have top := stages V.omega ((V.mem_succ _ _).mpr (.inl wa)) H wh
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have lim : ¬ ∃ i, V.mem i V.omega ∧ V.omega = V.succ i := by
    rintro ⟨i,io,e⟩
    have so := V.laws.infinity.1.2 _ io
    rw [← e] at so
    exact IU16410.not_self V _ so
  have cover := (rule _ _ wh).2 lim
  have next {i X : V.obj} (io : V.mem i V.omega) (ix : V.atPair F i X) :
      ∃ Z, sharpMarkedDefBase V A X Z ∧ V.sub Z H := by
    have so := V.laws.infinity.1.2 _ io
    have sz := (m.2 _ (nat _ so)).2
    exact ⟨_,(rule _ _ sz).1 _ _ ((V.mem_succ _ _).mpr (.inr rfl)) rfl ix,
      top.2.1 _ _ so sz⟩
  refine ⟨⟨?_,?_⟩,fun n no => (top.2.2 _ (ord_mem V.omega_ord no)).mpr no⟩
  · intro x y xh yh
    obtain ⟨i,X,io,ix,xx⟩ := (cover _).mp xh
    obtain ⟨j,J,jo,jj,yj⟩ := (cover _).mp yh
    have common : ∃ k K, V.mem k V.omega ∧ V.atPair F k K ∧ V.mem x K ∧ V.mem y K := by
      rcases V.omega_ord.2.2 _ _ io jo with ij|ij|ji
      · subst j
        exact ⟨i,J,io,jj,((map_at m ix).symm.trans (map_at m jj)) ▸ xx,yj⟩
      · exact ⟨j,J,jo,jj,(st _ _ jo jj).2.1 _ _ ij ix _ xx,yj⟩
      · exact ⟨i,X,io,ix,xx,(st _ _ io ix).2.1 _ _ ji jj _ yj⟩
    obtain ⟨_,_,ko,kk,xk,yk⟩ := common
    obtain ⟨_,step,sub⟩ := next ko kk
    exact sub _ (sharp_actual_em_step_pair step xk yk)
  · intro x xh
    obtain ⟨i,X,io,ix,xx⟩ := (cover _).mp xh
    obtain ⟨_,step,sub⟩ := next io ix
    exact sub _ (sharp_actual_em_step_union step (st _ _ io ix).1 xx)

/-- Two successors simultaneously bound every Kuratowski pair over Y. -/
theorem sharp_actual_em_limit_pairs (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (hist : relativeHistory V (sharpMarkedDefBase V A) a F) (last : V.atPair F a U)
    (ba : V.mem b a) (by' : V.atPair F b Y) :
    ∃ j Z, V.mem j a ∧ V.atPair F j Z ∧ V.sub Y Z ∧
      ∀ x y, V.mem x Y → V.mem y Y → V.mem (V.ordered x y) Z := by
  obtain ⟨W,ia,iw,p,_⟩ := sharp_actual_em_limit_next oa lim hist last ba by'
  obtain ⟨Z,ja,jz,q,_⟩ := sharp_actual_em_limit_next oa lim hist last ia iw
  have tr {i X} (ia : V.mem i a) (ix : V.atPair F i X) :=
    (sharp_actual_em_history_stages oa hist i ((V.mem_succ _ _).mpr (.inl ia)) X ix).1
  refine ⟨_,Z,ja,jz,fun _ h => sharp_em_marked_def_base_contains_transitive q (tr ia iw) _
    (sharp_em_marked_def_base_contains_transitive p (tr ba by') _ h),?_⟩
  exact fun _ _ x y => sharp_actual_em_step_pair q (sharp_actual_em_step_pair p x x)
    (sharp_actual_em_step_pair p x y)

/-- A single strict earlier stage contains every padded code, even
when the program bounds are nonstandard and unbounded in omega. -/
theorem sharp_actual_em_limit_codes (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (hist : relativeHistory V (sharpMarkedDefBase V A) a F) (last : V.atPair F a U)
    (wu : V.mem V.omega U)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P C) :
    ∃ i X, V.mem i a ∧ V.atPair F i X ∧ V.mem V.omega X ∧
      V.mem (sharpChildrenTags V) X ∧ V.mem (sharpLiteralMasks V) X ∧ V.sub C X := by
  have stages := sharp_actual_em_history_stages oa hist
  have top := stages a ((V.mem_succ _ _).mpr (.inr rfl)) U last
  have wa := (top.2.2 _ V.omega_ord).mp wu
  have wh : V.atPair F V.omega (V.app F V.omega) := by
    obtain ⟨_,_,rfl,m,_⟩ := hist
    exact (m.2 _ ((V.mem_succ _ _).mpr (.inl wa))).2
  obtain ⟨cl,oh⟩ := sharp_actual_em_omega_stage oa hist wa wh
  have st {i X} (ia : V.mem i a) (ix : V.atPair F i X) :=
    stages i ((V.mem_succ _ _).mpr (.inl ia)) X ix
  have next := fun {i X} => sharp_actual_em_limit_next (b := i) (Y := X) oa lim hist last
  obtain ⟨B,ba,ib,_,_⟩ := next wa wh
  have wb := ((st ba ib).2.2 _ V.omega_ord).mpr ((V.mem_succ _ _).mpr (.inr rfl))
  have hb := (st ba ib).2.1 _ _ ((V.mem_succ _ _).mpr (.inr rfl)) wh
  have eb := oh _ V.laws.infinity.1.1
  have pairs (i : V.obj) (io : V.mem i V.omega) : V.mem (V.ordered i V.empty) B :=
    hb _ (cl.pair _ _ (cl.pair _ _ (oh _ io) (oh _ io)) (cl.pair _ _ (oh _ io) eb))
  obtain ⟨J,ja,ij,bj,_⟩ := next ba ib
  obtain ⟨Z,za,iz,jz,_⟩ := next ja ij
  obtain ⟨W,wa',iw,zw,_⟩ := next za iz
  have tails := sharp_actual_em_step_tail bj (st ba ib).1 wb pairs
  have sub1 := sharp_em_marked_def_base_contains_transitive bj (st ba ib).1
  have sub2 := sharp_em_marked_def_base_contains_transitive jz (st ja ij).1
  have sub3 := sharp_em_marked_def_base_contains_transitive zw (st za iz).1
  have hj : V.sub (V.app F V.omega) J := fun _ h => sub1 _ (hb _ h)
  have ww := sub3 _ (sub2 _ (sub1 _ wb))
  have full := fun {d D f} => sharp_actual_em_stage_padded_map cl oh hj (st za iz).1
    tails jz zw (b := d) (U := D) (f := f)
  obtain ⟨k,K,ka,ik,wk,pp⟩ := sharp_actual_em_limit_pairs oa lim hist last wa' iw
  obtain ⟨x,X,xa,ix,kx,qq⟩ := sharp_actual_em_limit_pairs oa lim hist last ka ik
  have hx : V.sub (V.app F V.omega) X :=
    fun _ h => kx _ (wk _ (sub3 _ (sub2 _ (hj _ h))))
  have tag (n : Nat) := oh _ (emCompiler_sharp_tag_natural V n)
  have child := cl.sUnion _ (cl.pair _ _ (cl.pair _ _ (tag 5) (tag 6))
    (cl.pair _ _ (tag 7) (tag 7)))
  have tail := cl.pair _ _ (cl.pair _ _ (tag 5) (tag 6)) (cl.pair _ _ (tag 7) (tag 7))
  have masks := cl.sUnion _ (cl.sUnion _ (cl.pair _ _
    (cl.pair _ _ (cl.pair _ _ eb (cl.pair _ _ (tag 0) (tag 1)))
      (cl.pair _ _ (cl.pair _ _ (tag 2) (tag 3)) (cl.pair _ _ (tag 4) (tag 4))))
    (cl.pair _ _ tail tail)))
  refine ⟨x,X,xa,ix,kx _ (wk _ ww),hx _ child,hx _ masks,?_⟩
  intro c cc
  obtain ⟨e,l,i,em,lm,io,rfl,_,_,d,dw,small,ltail⟩ := (stock _).mp cc
  have key := full dw lm (fun _ h => oh _ (lm.2 _ h).1) ltail
  have bounds (t : V.obj) (to' : V.mem t V.omega) (z : V.obj) (zy : V.mem z (V.app e t)) :
      V.mem t (sharpTag V 8) ∧ ∃ u v, V.mem u d ∧ V.mem v d ∧ z = V.ordered u v := by
    obtain ⟨u,v,_,_,rfl⟩ := (p z).mp ((V.laws.power_spec _ _).mp (em.2 _ to').1 _ zy)
    obtain ⟨t8,ud,vd⟩ := small t u v ⟨_,(em.2 _ to').2,zy⟩
    exact ⟨t8,u,v,ud,vd,rfl⟩
  have rows (t : V.obj) (to' : V.mem t V.omega) : V.mem (V.app e t) (V.app F V.omega) :=
    sharp_actual_em_stage_square cl oh dw (fun z zy => (bounds _ to' _ zy).2)
  have etail (t : V.obj) (to' : V.mem t V.omega) (large : ¬ V.mem t (sharpTag V 8)) :
      V.atPair e t V.empty := by
    have eq := V.laws.ext (V.app e t) V.empty fun z =>
      ⟨fun zy => (large (bounds _ to' z zy).1).elim,fun h => (V.laws.empty_spec _ h).elim⟩
    exact eq ▸ (em.2 _ to').2
  have tab := full (emCompiler_sharp_tag_natural V 8) em rows etail
  exact qq _ _ (pp _ _ tab key) (wk _ ((st wa' iw).1 _ ww _ io))

end IU13B2.Dyadic.InternalTree.Loom
