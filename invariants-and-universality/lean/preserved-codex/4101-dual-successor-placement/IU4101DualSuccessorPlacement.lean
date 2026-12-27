import IU4101FirstSuccessorPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction
open IU4101FirstSuccessorPlacement IU4101BottomWords IU4101BottomRecords
open IU4101LookupBank IU4101LookupSeparation IU4101DenseMixed Classical
noncomputable section
namespace IU4101DualSuccessorPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem lo_le_self (a : N M) : lo a ≤ a := by
  have h := cpL (lo a) (hi a)
  rwa [pair_split] at h

theorem hi_le_self (a : N M) : hi a ≤ a := by
  have h := cpR (lo a) (hi a)
  rwa [pair_split] at h

theorem pop_le_self (a n : N M) : pop a n ≤ a := by
  let p (n : N M) := pop a n ≤ a
  have step : Step (M:=M) (fun _ v => hi v) := fun _ y => y.hi
  suffices h : p n from h
  apply IU823FO.D.ind (r:=p) _ _ _ n
  · let q := (Num.const (A:=base M) a).iter (s:=fun _ _ x => hi x) (Num.norm (V.root M))
      (Num.norm (V.last (base M).up)).hi
    exact ((q.eq (Num.const a)).or (q.lt (Num.const a))).congr
      (fun t => by unfold p; exact Iff.rfl)
  · unfold p pop
    rw [iter_zero _ step]
    exact IU823FO.refl _
  · intro j ih
    unfold p pop at ih ⊢
    rw [iter_succ _ step]
    exact ll (hi_le_self _) ih

theorem look_le_self (a j : N M) : look a j ≤ a := by
  unfold look
  exact ll (lo_le_self _) (ll (pop_le_self _ _) (hi_le_self _))

def prefixWord (n : N M) := tab n id

theorem prefix_read {n k : N M} (h : k < n) :
    look (prefixWord n) k = k := look_tab (graph_exists (Num.norm (V.root M))) h

def rowProfiles (z i D : M.obj) (c : N M) :=
  profile (symbolAt z i D (lo c)) (nameAt z D (hi c)).v

theorem row_profiles_inside (z i D : M.obj) : Inside (rowProfiles z i D) := by
  let k := Num.norm (V.root M)
  exact graph_exists (profile_code (symbol_at_code (V.const z) (V.const i) (V.const D) k.lo)
    (name_at_code (V.const z) (V.const D) k.hi).v)

def Sufficient (z i D : M.obj) (B n : N M) :=
  ∀ a b : N M, a ≤ B → b ≤ B →
    (∀ j : N M, j < n →
      profile (symbolAt z i D a) (nameAt z D j).v =
        profile (symbolAt z i D b) (nameAt z D j).v) →
      symbolAt z i D a = symbolAt z i D b

theorem sufficient_prefix (z i D : M.obj) (B : N M) :
    ∃ n : N M, B < n ∧ Sufficient z i D B n := by
  obtain ⟨m,h⟩ := finite_visible_restriction (row_profiles_inside z i D) (S B)
  refine ⟨plus (S B) m,tll (next B) (leP (S B) m),?_⟩
  intro a b ha hb eq
  have h' := (h a b (ltS.mpr ha) (ltS.mpr hb)).mp
    (fun j jm => by simp only [rowProfiles,lo_cp,hi_cp]; exact eq j (tll jm (leQ _ _)))
  apply (same_profile_iff z i D ((exact_symbol_alphabet _ _ _ _).mp ⟨a,rfl⟩)
    ((exact_symbol_alphabet _ _ _ _).mp ⟨b,rfl⟩)).mp
  rintro e ⟨j,rfl⟩
  simpa only [rowProfiles,lo_cp,hi_cp] using h' j


theorem all_keys_visible (z i D : M.obj) (n w B : N M) (hw : w ≤ B) (hn : B < n) :
    ∀ j : N M, j < lo w → keyVisible (tripleWord z i D w) (wordAt z D (prefixWord n)) (lo (prefixWord n)) j := by
  intro j h
  let k := lo (look w j)
  have kn : k < n := llt (ll (lo_le_self _) (ll (look_le_self _ _) hw)) hn
  have pkn : k < lo (prefixWord n) := by simpa only [prefixWord,lo_tab] using kn 
  refine ⟨k,pkn,?_⟩
  rw [(triple_word_spec z i D w).2 _ h,asN_v,key_at,
    (word_at_is_word z D (prefixWord n)).2 _ pkn,asN_v,prefix_read kn]

theorem retained_full (T U : M.obj) (n r : N M) :
    (∀ j : N M, j < r → keyVisible T U n j) →
     lo (retained T U n r) = r ∧ ∀ j : N M, j < r → look (retained T U n r) j = cp j 0 := by
  let P (r : N M) := (∀ j : N M, j < r → keyVisible T U n j) →
    lo (retained T U n r) = r ∧ ∀ j : N M, j < r → look (retained T U n r) j = cp j 0
  suffices h : P r from h
  apply IU823FO.D.ind (r:=P) _ _ _ r
  · let v := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    let rr := retained_code (V.const T) (V.const U) (Num.const n) v
    exact (D.allN ((j.lt v.up).imp (visible_code (V.const T) (V.const U) (Num.const n) j))).imp
      ((rr.lo.eq v).and (D.allN ((j.lt v.up).imp ((rr.up.look j).eq (j.cp (Num.const 0))))))
  · intro _
    have e : retained T U n 0 = 0 :=
      iter_zero 0 (fun a b => retain_step_code (V.const T) (V.const U) (Num.const n) a b)
    exact ⟨by rw [e,lo_zero],fun j h => (lt0 j h).elim⟩
  · intro r ih h
    have le := ih (fun j jh => h j (IU823FO.trans jh (next r)))
    have rk := h r (next r)
    rw [retain_succ,retainStep,ite_eq_left rk]
    refine ⟨by rw [append_length,le.1],fun j jh => ?_⟩
    rcases ltS.mp jh with rfl|e
    · exact (congrArg (look (IU4101SingleMatching.appendPair (retained T U n _) _ 0)) le.1).symm.trans (append_final _ _)
    · have p := IU4101SingleMatching.append_pre (retained T U n r) r 0
      have q : j < lo (retained T U n r) := le.1.symm ▸ e
      rw [←p.2 j q,le.2 j e]

theorem full_trace (z i D : M.obj) (n w B : N M) (hw : w ≤ B) (hn : B < n) :
    lo (trace z i D (prefixWord n) w) = lo w ∧
    ∀ j : N M, j < lo w → look (trace z i D (prefixWord n) w) j = cp j 0 :=
  retained_full _ _ _ _ (all_keys_visible z i D n w B hw hn)

theorem full_triples (z i D : M.obj) (n w B : N M) (hw : w ≤ B) (hn : B < n) :
    lo (restrictedTriples z i D (prefixWord n) w) = lo w ∧
    ∀ j : N M, j < lo w → look (restrictedTriples z i D (prefixWord n) w) j =
      restrTriple z i D (prefixWord n) (look w j) := by
  have tr := full_trace z i D n w B hw hn
  refine ⟨by rw [restrictedTriples,lo_tab,tr.1],fun j jh => ?_⟩
  let u := prefixWord n
  let a := trace z i D u w
  have atj : j < lo a := tr.1.symm ▸ jh
  have rep : Inside (fun k => restrTriple z i D u (look w (lo (look a k)))) :=
    graph_exists (restr_triple_code (V.const z) (V.const i) (V.const D) (Num.const u)
      ((Num.const w).look (((Num.const a).look (Num.norm (V.root M))).lo)))
  unfold restrictedTriples
  change look (tab (lo a) (fun k => restrTriple z i D u (look w (lo (look a k))))) j = _
  rw [look_tab rep atj,tr.2 _ jh,lo_cp]


theorem restricted_word_reflects (z i D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (suff : Sufficient z i D B n)
    (eq : restrictWord z i D (prefixWord n) a = restrictWord z i D (prefixWord n) b) :
    upperWord z i D a = upperWord z i D b := by
  have len : lo a = lo b := by
    have h := congrArg lo eq
    simpa only [restrictWord,lo_tab] using h
  apply IU311Internal.On.ext (len ▸ (upper_word_spec z i D a).1.1) (upper_word_spec z i D b).1.1
  intro j jh
  let k : N M := ⟨j,IU311Internal.bounded_nat (lo b) j jh⟩
  have ka : k < lo a := len.symm ▸ jh
  have ea := (upper_word_spec z i D a).2 j ka
  have eb := (upper_word_spec z i D b).2 j jh
  rw [ea,eb,show asN M j = k from asN_v k]
  have r := congrArg (fun w => look w k) eq
  rw [restrict_word_read z i D (prefixWord n) a ka,restrict_word_read z i D (prefixWord n) b jh] at r
  obtain ⟨tags,vec⟩ := restriction_readback _ _ _ _ _ r
  refine suff _ _ (ll (look_le_self _ _) ha) (ll (look_le_self _ _) hb) (fun j jn => ?_)
  have vv := vec j (by simpa only [prefixWord,lo_tab] using jn)
  unfold profile
  rw [prefix_read jn] at vv
  rw [tags,vv]

theorem restricted_triple_reflects (z i D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (hn : B < n) (suff : Sufficient z i D B n)
    (eq : restrTriple z i D (prefixWord n) a = restrTriple z i D (prefixWord n) b) :
    tripleAt z i D a = tripleAt z i D b := by
  obtain ⟨positions,rest⟩ := cp_inj eq
  obtain ⟨stamp,words⟩ := cp_inj rest
  have ka : lo a < n := llt (ll (lo_le_self _) ha) hn
  have pos : lo a < lo (prefixWord n) := by simpa only [prefixWord,lo_tab] using ka
  have keyEq (m : N M) := key_places_read z D (prefixWord n) m pos
  have ea := (keyEq (lo a)).mpr (by rw [prefix_read ka])
  have eb := (keyEq (lo b)).mp (positions ▸ ea)
  rw [prefix_read ka] at eb
  have w := restricted_word_reflects z i D (ll (hi_le_self _) (ll (hi_le_self _) ha))
    (ll (hi_le_self _) (ll (hi_le_self _) hb)) suff words
  unfold tripleAt
  rw [eb,stamp,w]

theorem restricted_triples_reflect (z i D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (hn : B < n) (suff : Sufficient z i D B n)
    (eq : restrictedTriples z i D (prefixWord n) a = restrictedTriples z i D (prefixWord n) b) :
    tripleWord z i D a = tripleWord z i D b := by
  obtain ⟨al,ar⟩ := full_triples z i D n a B ha hn
  obtain ⟨bl,br⟩ := full_triples z i D n b B hb hn
  have len : lo a = lo b := al.symm.trans ((congrArg lo eq).trans bl)
  apply IU311Internal.On.ext (len ▸ (triple_word_spec z i D a).1.1)
    (triple_word_spec z i D b).1.1
  intro j jh
  let k : N M := ⟨j,IU311Internal.bounded_nat (lo b) j jh⟩
  have ka : k < lo a := len.symm ▸ jh
  rw [(triple_word_spec z i D a).2 j ka,(triple_word_spec z i D b).2 j jh,
    show asN M j = k from asN_v k]
  have r := congrArg (fun w => look w k) eq
  rw [ar k ka,br k jh] at r
  exact restricted_triple_reflects z i D (ll (look_le_self _ _) ha)
    (ll (look_le_self _ _) hb) hn suff r

/-- The actual finite prospective lower word makes the compiled
    restriction injective on any bounded stock of semantic upper
    records. Every retained key is a real lower letter in that word. -/
theorem actual_upper_records_reflect (z i D : M.obj) {n a b B : N M}
    (ha : a ≤ B) (hb : b ≤ B) (hn : B < n) (suff : Sufficient z i D B n)
    (eq : restrictRecord z i D (prefixWord n) a = restrictRecord z i D (prefixWord n) b) :
    packedRecord z i D a = packedRecord z i D b := by
  obtain ⟨m,r⟩ := cp_inj eq
  obtain ⟨w,t⟩ := cp_inj r
  have a1 := hi_le_self a
  have b1 := hi_le_self b
  have first := restricted_word_reflects z i D (ll (lo_le_self _) (ll a1 ha))
    (ll (lo_le_self _) (ll b1 hb)) suff w
  have second := restricted_triples_reflect z i D (ll (hi_le_self _) (ll a1 ha))
    (ll (hi_le_self _) (ll b1 hb)) hn suff t
  unfold packedRecord
  rw [m,first,second]


def upperRecord (w j : N M) := lo (look w j)
def lowerCandidate (n m : N M) := cp m (prefixWord n)

private theorem succ_eq2 (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
private theorem zero_ne_succ2 (a : N M) : (0 : N M) ≠ S a := (sn a).symm
private theorem one_is_succ2 (M : Model.{u}) : (1 : N M) = S 0 := rfl
attribute [local simp] sn succ_eq2 zero_ne_succ2 one_is_succ2

theorem upper_header_separates (z i D : M.obj) (rank off low a b : N M)
    (h : lo a ≠ lo b) :
    DistinctWords (lowerTemplate z i D rank off low a) (lowerTemplate z i D rank off low b) := by
  obtain ⟨_,_,h3,h4⟩ := stages M
  have jh := IU823FO.trans h3 h4
  apply visible_offset_separates (i:=S (S (1 : N M)))
  · simpa only [lowerTemplate,fieldWord,lo_tab] using jh
  · simpa only [lowerTemplate,fieldWord,lo_tab] using jh
  · unfold lowerTemplate
    rw [field_read _ _ _ _ _ jh,field_read _ _ _ _ _ jh]
    simpa [fields,constField] using h

theorem upper_data_separates (z i D : M.obj) (rank off low a b : N M)
    (h : hi (restrictRecord z i D (hi low) a) ≠ hi (restrictRecord z i D (hi low) b)) :
    DistinctWords (lowerTemplate z i D rank off low a) (lowerTemplate z i D rank off low b) := by
  obtain ⟨_,_,_,h4⟩ := stages M
  apply visible_offset_separates (i:=S (S (S (1 : N M))))
  · simpa only [lowerTemplate,fieldWord,lo_tab] using h4
  · simpa only [lowerTemplate,fieldWord,lo_tab] using h4
  · unfold lowerTemplate
    rw [field_read _ _ _ _ _ h4,field_read _ _ _ _ _ h4]
    simpa [fields,constField] using h

theorem actual_upper_templates_separate (z i D : M.obj) (rank off w n : N M)
    (nw : w < n) (suff : Sufficient z i D w n) {j k : N M}
    (hne : packedRecord z i D (upperRecord w j) ≠ packedRecord z i D (upperRecord w k)) :
    DistinctWords (lowerTemplate z i D rank off (lowerCandidate n 0) (upperRecord w j))
      (lowerTemplate z i D rank off (lowerCandidate n 0) (upperRecord w k)) := by
  by_cases header : lo (upperRecord w j) = lo (upperRecord w k)
  · apply upper_data_separates
    intro e
    rw [lowerCandidate,hi_cp] at e
    have r : restrictRecord z i D (prefixWord n) (upperRecord w j) =
        restrictRecord z i D (prefixWord n) (upperRecord w k) := by
      let a := restrictRecord z i D (prefixWord n) (upperRecord w j)
      let b := restrictRecord z i D (prefixWord n) (upperRecord w k)
      have m : lo a = lo b := by simpa only [a,b,restrictRecord,lo_cp] using header
      change hi a = hi b at e
      change a = b
      calc
        a = cp (lo a) (hi a) := (pair_split _).symm
        _ = cp (lo b) (hi b) := by rw [m,e]
        _ = b := pair_split _
    exact hne (actual_upper_records_reflect z i D (ll (lo_le_self _) (look_le_self _ _))
      (ll (lo_le_self _) (look_le_self _ _)) nw suff r)
  · exact upper_header_separates _ _ _ _ _ _ _ _ header

theorem lower_variable (z i D : M.obj) (rank off loRec upRec : N M) :
    Variable (lowerTemplate z i D rank off loRec upRec) := by
  obtain ⟨h1,h2,h3,h4⟩ := stages M
  have h := IU823FO.trans (IU823FO.trans h1 h2) (IU823FO.trans h3 h4)
  refine ⟨1,by simpa only [lowerTemplate,fieldWord,lo_tab] using h,?_⟩
  unfold lowerTemplate
  rw [field_read _ _ _ _ _ h]
  simp [fields,variableField]

def dualDemand (z i D : M.obj) (rank w n : N M) :=
  tab (lo w) (fun j => cp (lowerTemplate z i D rank 0 (lowerCandidate n 0) (upperRecord w j)) (hi (look w j)))

theorem dual_demand_read (z i D : M.obj) (rank w n : N M) {j : N M} (jh : j < lo w) :
    look (dualDemand z i D rank w n) j =
      cp (lowerTemplate z i D rank 0 (lowerCandidate n 0) (upperRecord w j)) (hi (look w j)) := by
  let jn := Num.norm (V.root M)
  let d := ((Num.const w).look jn).lo
  have t : Num (base M) (fun x => lowerTemplate z i D rank 0 (lowerCandidate n 0) (upperRecord w (asN M x))) :=
    field_word_code (Num.const (constField rank)) (Num.const (variableField 0))
      (Num.const (constField (lo (hi (lowerCandidate n 0))))) ((Num.const 0).cp d.lo)
      ((Num.const 0).cp (restrict_record_code (V.const z) (V.const i) (V.const D)
        (Num.const (hi (lowerCandidate n 0))) d).hi)
  exact look_tab (a:=fun j => cp (lowerTemplate z i D rank 0 (lowerCandidate n 0) (upperRecord w j))
    (hi (look w j))) (graph_exists (t.cp ((Num.const w).look jn).hi)) jh

def UniformLookup (r : Real M) :=
  ∀ w p b : N M,
    (∀ i : N M, i < lo w → Variable (pattern w i)) →
    (∀ i j : N M, i < lo w → j < lo w → i ≠ j →
      DistinctWords (pattern w i) (pattern w j)) →
    ∃ n : N M, lo n = p ∧ b < n ∧
      ∀ j : N M, j < lo w → bit r (address w n j) = desired w j

theorem shared_lookup_exists (M : Model.{u}) : ∃ r : Real M, UniformLookup r :=
  actual_lookup_from_visible_distinctions M

theorem place_first_successor_with_lookup (table : Real M) (actual : UniformLookup table)
    (z i D p K : M.obj) (rank w part lower : N M)
    (raw : IU311Internal.Raw M p K)
    (diff : ∀ j k : N M, j < lo w → k < lo w → j ≠ k →
      outputAt p z D (lowerRecord w j) ≠ outputAt p z D (lowerRecord w k)) :
    ∃ m : N M, lo m = part ∧ lower < m ∧
      Valid z i D (candidate w m) ∧
      ∀ j : N M, j < lo w →
        bit table (edgeIndex z i D rank (lowerRecord w j) (candidate w m)) =
          IU823FO.bool (hi (look w j)) := by
  let d := demand z i D rank w
  have len : lo d = lo w := lo_tab _ _
  have read (j : N M) (jh : j < lo d) :
      pattern d j = upperTemplate z i D rank 0 (lowerRecord w j) (candidate w 0) := by
    unfold pattern
    rw [demand_read z i D rank w (len ▸ jh),lo_cp]
  have vars (j : N M) (jh : j < lo d) : Variable (pattern d j) := by
    rw [read j jh]
    exact upper_variable _ _ _ _ _ _ _
  have dt (j k : N M) (jh : j < lo d) (kh : k < lo d) (ne : j ≠ k) :
      DistinctWords (pattern d j) (pattern d k) := by
    rw [read j jh,read k kh]
    exact actual_lower_templates_separate raw z i D rank 0 w 0 (len ▸ jh) (diff j k (len ▸ jh) (len ▸ kh) ne)
  obtain ⟨m,mp,mh,r⟩ := actual d part lower vars dt
  refine ⟨m,mp,mh,candidate_valid z i D w m,fun j jh => ?_⟩
  have h := r j (len.symm ▸ jh)
  have ca : cp (plus m 0) (hi (candidate w 0)) = candidate w m := by simp [candidate]
  unfold address desired at h
  rw [read j (len.symm ▸ jh),upper_template_exact,ca,demand_read z i D rank w jh,hi_cp] at h
  exact h


def UpperArm (table : Real M) :=
  ∀ (z i D p K : M.obj) (rank w part lower : N M),
    IU311Internal.Raw M p K →
    (∀ j k : N M, j < lo w → k < lo w → j ≠ k →
      outputAt p z D (lowerRecord w j) ≠ outputAt p z D (lowerRecord w k)) →
    ∃ m : N M, lo m = part ∧ lower < m ∧ Valid z i D (candidate w m) ∧
      ∀ j : N M, j < lo w →
        bit table (edgeIndex z i D rank (lowerRecord w j) (candidate w m)) =
          IU823FO.bool (hi (look w j))

def LowerArm (table : Real M) :=
  ∀ (z i D : M.obj) (rank w part lower : N M),
    (∀ j k : N M, j < lo w → k < lo w → j ≠ k →
      packedRecord z i D (upperRecord w j) ≠ packedRecord z i D (upperRecord w k)) →
    ∃ n m : N M, lo m = part ∧ lower < m ∧ n ≠ 0 ∧
      ∀ j : N M, j < lo w →
        bit table (edgeIndex z i D rank (lowerCandidate n m) (upperRecord w j)) =
          IU823FO.bool (hi (look w j))

theorem place_bottom_with_lookup (table : Real M) (actual : UniformLookup table) :
    LowerArm table := by
  intro z i D rank w part lower diff
  obtain ⟨n,nw,suf⟩ := sufficient_prefix z i D w
  let d := dualDemand z i D rank w n
  have len : lo d = lo w := lo_tab _ _
  have read (j : N M) (jh : j < lo d) :
      pattern d j = lowerTemplate z i D rank 0 (lowerCandidate n 0) (upperRecord w j) := by
    unfold pattern
    rw [dual_demand_read z i D rank w n (len ▸ jh),lo_cp]
  have vars (j : N M) (jh : j < lo d) : Variable (pattern d j) := by
    rw [read j jh]
    exact lower_variable _ _ _ _ _ _ _
  have dt (j k : N M) (jh : j < lo d) (kh : k < lo d) (ne : j ≠ k) :
      DistinctWords (pattern d j) (pattern d k) := by
    rw [read j jh,read k kh]
    exact actual_upper_templates_separate z i D rank 0 w n nw suf (diff j k (len ▸ jh) (len ▸ kh) ne)
  obtain ⟨m,mp,mh,r⟩ := actual d part lower vars dt
  refine ⟨n,m,mp,mh,fun eq => lt0 w (eq ▸ nw),fun j jh => ?_⟩
  have h := r j (len.symm ▸ jh)
  have ca : cp (plus m 0) (hi (lowerCandidate n 0)) = lowerCandidate n m := by simp [lowerCandidate]
  unfold address desired at h
  rw [read j (len.symm ▸ jh),lower_template_exact,ca,dual_demand_read z i D rank w n jh,hi_cp] at h
  exact h


/-- One actual immutable table simultaneously supplies both real
    ordinary finite placement directions on the first two physical
    sorts. No separate edge-coloring witness for the two directions. -/
theorem actual_shared_two_sort_placement (M : Model.{u}) :
    ∃ table : Real M, UpperArm table ∧ LowerArm table := by
  obtain ⟨table,h⟩ := shared_lookup_exists M
  exact ⟨table,place_first_successor_with_lookup table h,place_bottom_with_lookup table h⟩

/-- The same fixed ordinary lookup has the dual first-successor arm.
    It places a *new genuine lower record with nonempty word*, with all
    demanded bits to any internally finite family of distinct actual
    packed upper records. The label can exceed any bound in any given
    arithmetic part. No prescribed physical cylinder/pool incidence or
    joint all-open fusion is claimed. -/
theorem actual_place_bottom_against_first_successor (M : Model.{u}) :
    ∃ r : Real M, ∀ (z i D : M.obj) (rank w part lower : N M),
      (∀ j k : N M, j < lo w → k < lo w → j ≠ k →
        packedRecord z i D (upperRecord w j) ≠ packedRecord z i D (upperRecord w k)) →
      ∃ n m : N M, lo m = part ∧ lower < m ∧ n ≠ 0 ∧
        (∀ j : N M, j < lo w →
          bit r (edgeIndex z i D rank (lowerCandidate n m) (upperRecord w j)) =
            IU823FO.bool (hi (look w j))) := by
  obtain ⟨table,_,down⟩ := actual_shared_two_sort_placement M
  exact ⟨table,down⟩


theorem lower_candidate_record (p z D : M.obj) (n m : N M) :
    PrintedRecord p z D (outputAt p z D (lowerCandidate n m)) :=
  (output_range p z D _).mp ⟨lowerCandidate n m,((output_stream_spec p z D).2 _).symm⟩

theorem lower_candidate_not_reserved {p K : M.obj} (raw : IU311Internal.Raw M p K)
    (z D : M.obj) (n m reserved : N M) (hn : n ≠ 0) :
    outputAt p z D (lowerCandidate n m) ≠ payload p reserved 0 M.empty := by
  unfold outputAt lowerCandidate
  rw [lo_cp,hi_cp]
  exact reserved_ne_nonempty raw (word_at_is_word _ _ _).1 (by
    simpa only [prefixWord,lo_tab] using hn)

end IU4101DualSuccessorPlacement
