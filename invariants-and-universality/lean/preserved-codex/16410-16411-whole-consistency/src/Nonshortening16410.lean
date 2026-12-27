import TapeMinimum16410

/-! Non-shortening on either factor, with no separation hypothesis
on the pseudometrics. The minimum is taken over all strictly affordable
within-arm paired tapes, before imposing any normal form. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A C D E f g h d e p v Q J x y n : M.obj} {bound : Radius M}

theorem scan_one (U : GroupCode M) {w s : M.obj}
    (W : M.Map w M.one U.carrier) (S : WordScan U w M.one s) :
    M.app s M.one = M.app w M.empty := by
  have z : M.mem M.empty M.one := (M.mem_succ _ _).mpr (.inr rfl)
  have a := S.step _ z
  rw [S.start] at a
  exact a.trans (U.unit_law _ (W.2 _ z).1).1

theorem minimum_one
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ac : M.sub A C) (ad : M.sub A D) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (JL : LiteralInclusion Base.group S.group p) (JR : LiteralInclusion Base.group V.group v)
    (IB : LiteralInclusion Base.group T.group f)
    (IL : LiteralInclusion S.group T.group g) (IR : LiteralInclusion V.group T.group h)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e)
    (same : Agrees M Base.group.carrier d e p v)
    (Qprod : M.Product M.omega M.omega Q) (hn : M.mem n M.omega)
    (into : M.mem x S.group.carrier ∨ M.mem x V.group.carrier)
    (initial : Admits S.group V.group T.group Q d e x T.group.id n bound) :
    Admits S.group V.group T.group Q d e x T.group.id M.one bound := by
  obtain ⟨m,hw,admitTape,least⟩ := min_tape_length hn initial
  obtain ⟨l,r,c,s,q,u,H,a,eq,le,lt⟩ := admitTape
  rcases M.pred _ hw with rfl|⟨j,jw,rfl⟩
  · exact (rc_pos a (eq.symm.trans H.tape.initial)).elim
  by_cases z : j = M.empty
  · subst j
    exact ⟨l,r,c,s,q,u,H,a,eq,le,lt⟩
  have zero := ((M.mem_succ _ _).mp (budget_zero_in_prefix jw)).resolve_right (Ne.symm z)
  have long := budget_succ_in_prefix jw zero
  obtain ⟨b,ab,ba,bb,bt⟩ := middle_price DL le lt
  obtain ⟨_,_,_,_,_,_,new,near,tm⟩ := normalize_factor_tape Base S V T ac ad cb db overlap JL JR IB IL IR
    DL DR same Qprod hw long H into b (fun a' he => by
      have e : a = a' := rc_inj (eq.symm.trans he)
      subst a'
      exact ⟨ab,ba⟩)
  exact (least _ ((M.mem_succ _ _).mpr (.inr rfl))
    (shorten_neighbors IL IR DL DR Qprod jw new near (b := b) tm bb bt)).elim

theorem signed_nonshortening_unit
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ac : M.sub A C) (ad : M.sub A D) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (JL : LiteralInclusion Base.group S.group p) (JR : LiteralInclusion Base.group V.group v)
    (IL : LiteralInclusion S.group T.group g) (IR : LiteralInclusion V.group T.group h)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e)
    (same : Agrees M Base.group.carrier d e p v)
    (P : PairGraph T.group Q S.group.carrier V.group.carrier g h d e M.empty J)
    (G : MetricCuts T.group J) (hit : bound.small J x T.group.id) :
    (M.mem x S.group.carrier → bound.small d x S.group.id) ∧
    (M.mem x V.group.carrier → bound.small e x V.group.id) := by
  have ab : M.sub A E := fun _ hx => cb _ (ac _ hx)
  obtain ⟨f,emb,lit⟩ := signed_chart_inclusion Base T ab
  have IB : LiteralInclusion Base.group T.group f := ⟨emb,lit⟩
  have ov := signed_factor_overlap Base S V T ab IL.sub overlap
  have zL := literal_unit IL
  have zR := literal_unit IR
  have agree (hx : M.mem x Base.group.carrier) (a : Radius M) :
      a.small d x S.group.id ↔ a.small e x V.group.id := by
    have u := same _ _ hx Base.group.unit_mem a
    rw [JL.read _ hx,JR.read _ hx,JL.embed.1.2.1,JR.embed.1.2.1] at u
    exact u
  by_cases into : M.mem x S.group.carrier ∨ M.mem x V.group.carrier
  · have xt := into.elim (IL.sub _) (IR.sub _)
    rcases tape_admits_of_cut IL IR P G xt T.group.unit_mem hit with ⟨eq,_⟩|⟨n,hw,A0⟩
    · constructor
      · intro _
        rw [eq,← zL]
        exact DL.diag _ S.group.unit_mem _
      intro _
      rw [eq,← zR]
      exact DR.diag _ V.group.unit_mem _
    obtain ⟨_,_,_,_,_,_,H,a,eq,le,_⟩ := minimum_one Base S V T ac ad cb db overlap JL JR IB IL IR DL DR same
      P.product hw into A0
    have row := H.paired _ ((M.mem_succ _ _).mpr (.inr rfl))
    rw [← scan_one T.group H.left H.scanL,← scan_one T.group H.right H.scanR,
      H.totalL,H.totalR,← budget_tape_one H.tape,eq] at row
    rcases row with ⟨r,c,hx,_,j⟩|⟨r,c,hx,_,j⟩
    · have eqr : a = r := rc_inj c
      subst r
      rw [← zL] at j
      have m := DL.upper _ _ hx S.group.unit_mem a bound le j
      exact ⟨fun _ => m,fun hy => (agree (ov _ hx hy) bound).mp m⟩
    have eqr : a = r := rc_inj c
    subst r
    rw [← zR] at j
    have m := DR.upper _ _ hx V.group.unit_mem a bound le j
    exact ⟨fun hy => (agree (ov _ hy hx) bound).mpr m,fun _ => m⟩
  exact ⟨fun h => (into (.inl h)).elim,fun h => (into (.inr h)).elim⟩

theorem signed_nonshortening
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ac : M.sub A C) (ad : M.sub A D) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (JL : LiteralInclusion Base.group S.group p) (JR : LiteralInclusion Base.group V.group v)
    (IL : LiteralInclusion S.group T.group g) (IR : LiteralInclusion V.group T.group h)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e)
    (same : Agrees M Base.group.carrier d e p v)
    (P : PairGraph T.group Q S.group.carrier V.group.carrier g h d e M.empty J)
    (G : MetricCuts T.group J) :
    (∀ x y, M.mem x S.group.carrier → M.mem y S.group.carrier → ∀ q : Radius M, q.small J x y → q.small d x y) ∧
    (∀ x y, M.mem x V.group.carrier → M.mem y V.group.carrier → ∀ q : Radius M, q.small J x y → q.small e x y) := by
  have move (x y) (hx : M.mem x T.group.carrier) (hy : M.mem y T.group.carrier)
      (q : Radius M) (hit : q.small J x y) :
      q.small J (T.group.prod x (T.group.inverse y)) T.group.id := by
    have h := (G.right _ _ _ (inverse_mem T.group hy) hx hy q).mp hit
    have eq : T.group.prod y (T.group.inverse y) = T.group.id := (T.group.inv_law y hy).2
    rw [eq] at h
    exact h
  have atUnit {w} {a : Radius M} (hit : a.small J w T.group.id) :=
    signed_nonshortening_unit Base S V T ac ad cb db overlap JL JR IL IR DL DR same P G hit
  constructor
  · intro x y hx hy q hit
    have k := (atUnit (move _ _ (IL.sub _ hx) (IL.sub _ hy) q hit)).1 (IL.mul_mem hx (IL.inv_mem hy))
    rw [← IL.mul hx (IL.inv_mem hy),← IL.inv hy] at k
    apply (DL.right _ _ _ (inverse_mem S.group hy) hx hy q).mpr
    exact (show S.group.prod y (S.group.inverse y) = S.group.id from (S.group.inv_law y hy).2).symm ▸ k
  intro x y hx hy q hit
  have k := (atUnit (move _ _ (IR.sub _ hx) (IR.sub _ hy) q hit)).2 (IR.mul_mem hx (IR.inv_mem hy))
  rw [← IR.mul hx (IR.inv_mem hy),← IR.inv hy] at k
  apply (DR.right _ _ _ (inverse_mem V.group hy) hx hy q).mpr
  exact (show V.group.prod y (V.group.inverse y) = V.group.id from (V.group.inv_law y hy).2).symm ▸ k
end IU16410.DouchaMixed
