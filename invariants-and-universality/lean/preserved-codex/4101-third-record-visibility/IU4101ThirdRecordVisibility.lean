import IU4101ThirdRestriction

open IU16410 IU823FO IU4101ADRecoding IU4101ThirdAlphabet IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdRecords IU4101ThirdProfile IU4101ThirdRestriction
open IU4101FirstSuccessorRestriction IU4101DualSuccessorPlacement IU4101DenseMixed Classical
noncomputable section
namespace IU4101ThirdRecordVisibility
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem all_keys2_visible (z i j D : M.obj) (n w B : N M) (hw : w ≤ B) (hn : B < n) :
    ∀ k : N M, k < lo w → keyVisible (tripleWord2 z i j D w) (upperWord z i D (prefixWord n))
      (lo (prefixWord n)) k := by
  intro k h
  let a := lo (look w k)
  have an : a < n := llt (ll (lo_le_self _) (ll (look_le_self _ _) hw)) hn
  have ha : a < lo (prefixWord n) := by simpa only [prefixWord,lo_tab] using an
  refine ⟨a,ha,?_⟩
  rw [(triple_word2_spec z i j D w).2 _ h,asN_v,(upper_word_spec z i D (prefixWord n)).2 _ ha,
    asN_v,prefix_read an]
  unfold triple2At key
  rw [IU311Internal.firstCode_exact]

theorem full_trace2 (z i j D : M.obj) (n w B : N M) (hw : w ≤ B) (hn : B < n) :
    lo (trace2 z i j D (prefixWord n) w) = lo w ∧
    ∀ k : N M, k < lo w → look (trace2 z i j D (prefixWord n) w) k = cp k 0 :=
  retained_full _ _ _ _ (all_keys2_visible z i j D n w B hw hn)

theorem full_restr_triples2 (z i j D : M.obj) (n w B : N M) (hw : w ≤ B) (hn : B < n) :
    lo (restrTriples2 z i j D (prefixWord n) w) = lo w ∧
    ∀ k : N M, k < lo w → look (restrTriples2 z i j D (prefixWord n) w) k =
      restrTriple2 z i j D (prefixWord n) (look w k) := by
  have tr := full_trace2 z i j D n w B hw hn
  refine ⟨by rw [restrTriples2,lo_tab,tr.1],fun k kh => ?_⟩
  let u := prefixWord n
  let a := trace2 z i j D u w
  have ak : k < lo a := tr.1.symm ▸ kh
  have rep : Inside (fun l => restrTriple2 z i j D u (look w (lo (look a l)))) :=
    graph_exists (restr_triple2_code (V.const z) (V.const i) (V.const j) (V.const D) (Num.const u)
      ((Num.const w).look (((Num.const a).look (Num.norm (V.root M))).lo)))
  unfold restrTriples2
  change look (tab (lo a) (fun l => restrTriple2 z i j D u (look w (lo (look a l))))) k = _
  rw [look_tab rep ak,tr.2 _ kh,lo_cp]

theorem restriction2_readback (z i D p q : M.obj) (u : N M)
    (eq : restrictLetter2 z i D p u = restrictLetter2 z i D q u) :
    tag p = tag q ∧ ∀ k : N M, k < lo u →
      rank2Digit p (symbolAt z i D (look u k)) = rank2Digit q (symbolAt z i D (look u k)) := by
  obtain ⟨tags,h⟩ := cp_inj eq
  exact ⟨tags,fun k kh => (vec2_read _ _ _ _ kh).symm.trans
    ((congrArg (fun w => look w k) h).trans (vec2_read _ _ _ _ kh))⟩

theorem restricted_word2_reflects (z i j D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (suff : Distinguishes z i j D B n)
    (eq : restrictWord2 z i j D (prefixWord n) a = restrictWord2 z i j D (prefixWord n) b) :
    upperWord2 z i j D a = upperWord2 z i j D b := by
  have len : lo a = lo b := by
    have k := congrArg lo eq
    simpa only [restrictWord2,lo_tab] using k
  apply IU311Internal.On.ext (len ▸ (upper2_spec z i j D a).1.1) (upper2_spec z i j D b).1.1
  intro r rh
  let k : N M := ⟨r,IU311Internal.bounded_nat (lo b) r rh⟩
  have ka : k < lo a := len.symm ▸ rh
  rw [(upper2_spec z i j D a).2 r ka,(upper2_spec z i j D b).2 r rh,
    show asN M r = k from asN_v k]
  have e := congrArg (fun w => look w k) eq
  rw [restrict_word2_read z i j D _ _ ka,restrict_word2_read z i j D _ _ rh] at e
  obtain ⟨tags,vec⟩ := restriction2_readback _ _ _ _ _ _ e
  refine suff _ _ (ll (look_le_self _ _) ha) (ll (look_le_self _ _) hb) (fun l lh => ?_)
  have v := vec l (by simpa only [prefixWord,lo_tab] using lh)
  unfold rank2Profile
  rw [prefix_read lh] at v
  rw [tags,v]

theorem restricted_triple2_reflects (z i j D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (hn : B < n) (suff : Distinguishes z i j D B n)
    (eq : restrTriple2 z i j D (prefixWord n) a = restrTriple2 z i j D (prefixWord n) b) :
    triple2At z i j D a = triple2At z i j D b := by
  obtain ⟨positions,rest⟩ := cp_inj eq
  obtain ⟨stamp,words⟩ := cp_inj rest
  have ka := llt (ll (lo_le_self _) ha) hn
  have pos : lo a < lo (prefixWord n) := by simpa only [prefixWord,lo_tab] using ka
  have h (m : N M) := places2_read z i D (prefixWord n) m pos
  have ea := (h (lo a)).mpr (by rw [prefix_read ka])
  have eb := (h (lo b)).mp (positions ▸ ea)
  rw [prefix_read ka] at eb
  have w := restricted_word2_reflects z i j D (ll (hi_le_self _) (ll (hi_le_self _) ha))
    (ll (hi_le_self _) (ll (hi_le_self _) hb)) suff words
  unfold triple2At
  rw [eb,stamp,w]

theorem restricted_triples2_reflect (z i j D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (hn : B < n) (suff : Distinguishes z i j D B n)
    (eq : restrTriples2 z i j D (prefixWord n) a = restrTriples2 z i j D (prefixWord n) b) :
    tripleWord2 z i j D a = tripleWord2 z i j D b := by
  obtain ⟨al,ar⟩ := full_restr_triples2 z i j D n a B ha hn
  obtain ⟨bl,br⟩ := full_restr_triples2 z i j D n b B hb hn
  have len := al.symm.trans ((congrArg lo eq).trans bl)
  apply IU311Internal.On.ext (len ▸ (triple_word2_spec z i j D a).1.1) (triple_word2_spec z i j D b).1.1
  intro r rh
  let k : N M := ⟨r,IU311Internal.bounded_nat (lo b) r rh⟩
  have ka : k < lo a := len.symm ▸ rh
  rw [(triple_word2_spec z i j D a).2 r ka,(triple_word2_spec z i j D b).2 r rh,
    show asN M r = k from asN_v k]
  have e := congrArg (fun w => look w k) eq
  rw [ar k ka,br k rh] at e
  exact restricted_triple2_reflects z i j D (ll (look_le_self _ _) ha)
    (ll (look_le_self _ _) hb) hn suff e

/-- One actual finite word of preceding letters separates all
    semantically distinct bounded rank-two records, while retaining all
    of their actual keys. This is the original visible-restriction
    proof ingredient at the second successor, not global placement. -/
theorem actual_bounded_record2_separation (z i j D : M.obj) (B : N M) :
    ∃ n : N M, B < n ∧ ∀ a b : N M, a ≤ B → b ≤ B →
      restrictRecord2 z i j D (prefixWord n) a = restrictRecord2 z i j D (prefixWord n) b →
      packed2 z i j D a = packed2 z i j D b := by
  obtain ⟨n,hn,suff⟩ := sufficient_prefix2 z i j D B
  refine ⟨n,hn,fun a b ha hb eq => ?_⟩
  obtain ⟨m,w⟩ := cp_inj eq
  obtain ⟨words,triples⟩ := cp_inj w
  have word := restricted_word2_reflects z i j D (ll (lo_le_self _) (ll (hi_le_self _) ha))
    (ll (lo_le_self _) (ll (hi_le_self _) hb)) suff words
  have tri := restricted_triples2_reflect z i j D (ll (hi_le_self _) (ll (hi_le_self _) ha))
    (ll (hi_le_self _) (ll (hi_le_self _) hb)) hn suff triples
  unfold packed2
  rw [m,word,tri]

end IU4101ThirdRecordVisibility
