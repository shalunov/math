import IU4101FirstSuccessorAlphabet

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift
open IU4101FirstSuccessorAlphabet IU4101BottomWords IU4101BottomRecords Classical
noncomputable section
namespace IU4101FirstSuccessorRecords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def WordOn (P : M.obj → Prop) (n : N M) (w : M.obj) :=
  IU311Internal.On M n.v w ∧ ∀ j, M.mem j n.v → P (read M w j)

def upperWord (z i D : M.obj) (v : N M) :=
  IU311Internal.tab M (lo v).v (fun j => symbolAt z i D (look v (asN M j)))

theorem upper_word_code {z i D : Γ → M.obj} {v : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dv : Num A v) :
    V A (fun t => upperWord (z t) (i t) (D t) (v t)) :=
  IU311Internal.vTab dv.lo.v (symbol_at_code dz.up di.up dd.up (dv.up.look (Num.norm (V.last A))))

theorem upper_word_spec (z i D : M.obj) (v : N M) :
    WordOn (Symbol z i D) (lo v) (upperWord z i D v) ∧
      ∀ j, M.mem j (lo v).v → read M (upperWord z i D v) j = symbolAt z i D (look v (asN M j)) := by
  have st := IU311Internal.tab_spec (lo v).v
    (symbol_at_code (V.const z) (V.const i) (V.const D)
      ((Num.const v).look (Num.norm (V.root M))))
  exact ⟨⟨st.1,fun j h => (exact_symbol_alphabet _ _ _ _).mp ⟨_,st.2 _ h⟩⟩,st.2⟩

def symbolIndex (z i D x : M.obj) := pick 0 (TraceP.Least (fun k => x = symbolAt z i D k))

theorem symbol_index_code {z i D x : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D) (dx : V A x) :
    Num A (fun t => symbolIndex (z t) (i t) (D t) (x t)) := by
  unfold symbolIndex TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  apply IU823FO.D.and (dx.up.eq (symbol_at_code dz.up di.up dd.up k))
  apply IU823FO.D.allN
  let l := Num.norm (V.last A.up)
  exact (l.lt k.up).imp (dx.up.up.eq (symbol_at_code dz.up.up di.up.up dd.up.up l)).neg

theorem symbol_index_read {z i D x : M.obj} (h : Symbol z i D x) :
    x = symbolAt z i D (symbolIndex z i D x) := by
  obtain ⟨k,hk⟩ := TraceP.least_exists
    ((V.const x).eq (symbol_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))))
    ((exact_symbol_alphabet _ _ _ _).mpr h)
  have e : symbolIndex z i D x = k :=
    pick_spec hk (fun _ h' => anti (TraceP.Least.le h' hk.1) (TraceP.Least.le hk h'.1))
  exact e.symm ▸ hk.1

theorem upper_word_complete {z i D w : M.obj} {n : N M} (h : WordOn (Symbol z i D) n w) :
    ∃ v : N M, lo v = n ∧ upperWord z i D v = w := by
  let f (j : N M) := symbolIndex z i D (read M w j.v)
  have rep : Inside f := graph_exists (symbol_index_code (V.const z) (V.const i)
    (V.const D) ((V.const w).rd (Num.norm (V.root M)).v))
  let v := tab n f
  have len : lo v = n := lo_tab _ _
  refine ⟨v,len,?_⟩
  apply IU311Internal.On.ext (len ▸ (upper_word_spec z i D v).1.1) h.1
  intro j hj
  let k : N M := ⟨j,IU311Internal.bounded_nat n j hj⟩
  have ig : M.mem j (lo v).v := len.symm ▸ hj
  rw [(upper_word_spec z i D v).2 _ ig,show asN M j = k from asN_v k]
  change symbolAt z i D (look (tab n f) k) = read M w j
  rw [look_tab rep hj]
  exact (symbol_index_read (h.2 _ hj)).symm

def Triple (z i D x : M.obj) :=
  ∃ key : M.obj, ∃ t n : N M, ∃ w : M.obj, letters z D key ∧ WordOn (Symbol z i D) n w ∧
    x = M.ordered key (M.ordered t.v w)

def tripleAt (z i D : M.obj) (k : N M) :=
  M.ordered (nameAt z D (lo k)).v (M.ordered (lo (hi k)).v (upperWord z i D (hi (hi k))))

theorem triple_at_code {z i D : Γ → M.obj} {k : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dk : Num A k) :
    V A (fun t => tripleAt (z t) (i t) (D t) (k t)) :=
  (name_at_code dz dd dk.lo).v.ord (dk.hi.lo.v.ord (upper_word_code dz di dd dk.hi.hi))

theorem triple_at_exact (z i D e : M.obj) :
    (∃ k : N M, e = tripleAt z i D k) ↔ Triple z i D e := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,lo (hi k),lo (hi (hi k)),_,⟨lo k,rfl⟩,(upper_word_spec z i D _).1,rfl⟩
  · rintro ⟨key,t,n,w,hk,hw,rfl⟩
    obtain ⟨v,_,rfl⟩ := upper_word_complete hw
    obtain ⟨k,rfl⟩ := hk
    refine ⟨cp k (cp t v),?_⟩
    simp [tripleAt]

def tripleIndex (z i D x : M.obj) := pick 0 (TraceP.Least (fun k => x = tripleAt z i D k))

theorem triple_index_code {z i D x : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D) (dx : V A x) :
    Num A (fun t => tripleIndex (z t) (i t) (D t) (x t)) := by
  unfold tripleIndex TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  apply IU823FO.D.and (dx.up.eq (triple_at_code dz.up di.up dd.up k))
  apply IU823FO.D.allN
  let l := Num.norm (V.last A.up)
  exact (l.lt k.up).imp (dx.up.up.eq (triple_at_code dz.up.up di.up.up dd.up.up l)).neg

theorem triple_index_read {z i D x : M.obj} (h : Triple z i D x) :
    x = tripleAt z i D (tripleIndex z i D x) := by
  obtain ⟨k,hk⟩ := TraceP.least_exists
    ((V.const x).eq (triple_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))))
    ((triple_at_exact _ _ _ _).mpr h)
  have e : tripleIndex z i D x = k :=
    pick_spec hk (fun _ h' => anti (TraceP.Least.le h' hk.1) (TraceP.Least.le hk h'.1))
  exact e.symm ▸ hk.1


def key (p : M.obj) := IU311Internal.firstCode M p

theorem key_at (z i D : M.obj) (k : N M) :
    key (tripleAt z i D k) = (nameAt z D (lo k)).v :=
  IU311Internal.firstCode_exact M _ _

def tripleWord (z i D : M.obj) (v : N M) :=
  IU311Internal.tab M (lo v).v (fun j => tripleAt z i D (look v (asN M j)))

theorem triple_word_code {z i D : Γ → M.obj} {v : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dv : Num A v) :
    V A (fun t => tripleWord (z t) (i t) (D t) (v t)) :=
  IU311Internal.vTab dv.lo.v (triple_at_code dz.up di.up dd.up (dv.up.look (Num.norm (V.last A))))

theorem triple_word_spec (z i D : M.obj) (v : N M) :
    WordOn (Triple z i D) (lo v) (tripleWord z i D v) ∧
    ∀ j, M.mem j (lo v).v → read M (tripleWord z i D v) j = tripleAt z i D (look v (asN M j)) := by
  have r := IU311Internal.tab_spec (lo v).v
    (triple_at_code (V.const z) (V.const i) (V.const D)
      ((Num.const v).look (Num.norm (V.root M))))
  exact ⟨⟨r.1,fun j jv => (triple_at_exact _ _ _ _).mp ⟨_,r.2 _ jv⟩⟩,r.2⟩

theorem triple_word_complete {z i D w : M.obj} {n : N M} (h : WordOn (Triple z i D) n w) :
    ∃ v : N M, lo v = n ∧ tripleWord z i D v = w := by
  let f (j : N M) := tripleIndex z i D (read M w j.v)
  have rep : Inside f := graph_exists (triple_index_code (V.const z) (V.const i)
    (V.const D) ((V.const w).rd (Num.norm (V.root M)).v))
  let v := tab n f
  have len : lo v = n := lo_tab _ _
  refine ⟨v,len,?_⟩
  apply IU311Internal.On.ext (len ▸ (triple_word_spec z i D v).1.1) h.1
  intro j hj
  let k : N M := ⟨j,IU311Internal.bounded_nat n j hj⟩
  have ig : M.mem j (lo v).v := len.symm ▸ hj
  rw [(triple_word_spec z i D v).2 _ ig,show asN M j = k from asN_v k]
  change tripleAt z i D (look (tab n f) k) = read M w j
  rw [look_tab rep hj]
  exact (triple_index_read (h.2 _ hj)).symm

def KeyDistinct (n : N M) (w : M.obj) :=
  ∀ j k : N M, j < n → k < n → key (read M w j.v) = key (read M w k.v) → j = k

theorem key_distinct_code {n : Γ → N M} {w : Γ → M.obj} (dn : Num A n) (dw : V A w) :
    IU823FO.D A (fun t => KeyDistinct (n t) (w t)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  exact (j.lt dn.up.up).imp ((k.lt dn.up.up).imp
    (((IU311Internal.vFirstCodeAll (dw.up.up.rd j.v)).eq
      (IU311Internal.vFirstCodeAll (dw.up.up.rd k.v))).imp (j.eq k)))

def Record (z i D r : M.obj) :=
  ∃ m n l : N M, ∃ a b : M.obj,
    WordOn (Symbol z i D) n a ∧ WordOn (Triple z i D) l b ∧ KeyDistinct l b ∧
      r = M.ordered m.v (M.ordered a b)

def packedRecord (z i D : M.obj) (j : N M) :=
  M.ordered (lo j).v
    (M.ordered (upperWord z i D (lo (hi j))) (tripleWord z i D (hi (hi j))))

def Valid (z i D : M.obj) (j : N M) :=
  KeyDistinct (lo (hi (hi j))) (tripleWord z i D (hi (hi j)))

theorem packed_valid_exact (z i D : M.obj) (j : N M) :
    Valid z i D j → Record z i D (packedRecord z i D j) := by
  intro h
  exact ⟨lo j,lo (lo (hi j)),lo (hi (hi j)),_,_,(upper_word_spec z i D _).1,
    (triple_word_spec z i D _).1,h,rfl⟩

theorem every_record_is_packed {z i D x : M.obj} (h : Record z i D x) :
    ∃ j : N M, Valid z i D j ∧ x = packedRecord z i D j := by
  obtain ⟨m,n,l,a,b,wa,wb,di,rfl⟩ := h
  obtain ⟨j,jl,rfl⟩ := upper_word_complete wa
  obtain ⟨k,kl,rfl⟩ := triple_word_complete wb
  refine ⟨cp m (cp j k),?_⟩
  exact ⟨by simpa only [Valid,hi_cp,kl] using di,by simp [packedRecord]⟩

def recordAt (z i D : M.obj) (j : N M) :=
  if Valid z i D j then packedRecord z i D j else packedRecord z i D (cp 0 (cp (tab 0 (fun _ => 0)) (tab 0 (fun _ => 0))))

theorem packed_record_code {z i D : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dj : Num A j) :
    V A (fun t => packedRecord (z t) (i t) (D t) (j t)) :=
  dj.lo.v.ord ((upper_word_code dz di dd dj.hi.lo).ord (triple_word_code dz di dd dj.hi.hi))

theorem record_at_code {z i D : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dj : Num A j) :
    V A (fun t => recordAt (z t) (i t) (D t) (j t)) :=
  V.ite (key_distinct_code dj.hi.hi.lo (triple_word_code dz di dd dj.hi.hi))
    (packed_record_code dz di dd dj) (packed_record_code dz di dd (Num.const _))

/-- Literal countable enumeration of all finite first-successor records,
    with genuine semantic distinct keys rather than distinct raw indices.
    Illegal repetitions map to the empty record and add no other values. -/
theorem actual_record_range (z i D x : M.obj) :
    (∃ j : N M, x = recordAt z i D j) ↔ Record z i D x := by
  constructor
  · rintro ⟨j,rfl⟩
    unfold recordAt
    split
    · rename_i h
      exact packed_valid_exact z i D j h
    · apply packed_valid_exact
      unfold Valid
      rw [hi_cp,hi_cp,lo_tab]
      exact fun _ _ h => (lt0 _ h).elim
  · intro h
    obtain ⟨j,legal,e⟩ := every_record_is_packed h
    exact ⟨j,by rwa [recordAt,ite_eq_left legal]⟩

def RecordStream (z i D : M.obj) :=
  IU311Internal.tab M M.omega (fun j => recordAt z i D (asN M j))

theorem actual_record_stream (z i D : M.obj) :
    IU311Internal.On M M.omega (RecordStream z i D) ∧
    ∀ x, (∃ j : N M, x = read M (RecordStream z i D) j.v) ↔ Record z i D x := by
  have r := IU311Internal.tab_spec M.omega
    (record_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M)))
  have h (j : N M) : read M (RecordStream z i D) j.v = recordAt z i D j := by
    have rd := r.2 _ j.ok
    rwa [asN_v] at rd
  exact ⟨r.1,fun x => (exists_congr fun j => by rw [h j]).trans (actual_record_range z i D x)⟩


theorem word_congr {P Q : M.obj → Prop} (equiv : ∀ x, P x ↔ Q x) (n : N M) (w : M.obj) :
    WordOn P n w ↔ WordOn Q n w :=
  and_congr_right (fun _ => forall_congr' fun _ => imp_congr_right fun _ => equiv _)

theorem record_family_exact {z i D U : M.obj}
    (eq : Alphabet z i D = Alphabet z i U) :
    ∀ r, Record z i D r ↔ Record z i U r := by
  have above (e : M.obj) : Symbol z i D e ↔ Symbol z i U e :=
    (alphabet_members _ _ _ _).symm.trans
      ((iff_of_eq (congrArg (M.mem e) eq)).trans (alphabet_members _ _ _ _))
  have below (e : M.obj) : letters z D e ↔ letters z U e :=
    marker_exact.symm.trans ((above (markerSymbol e)).trans marker_exact)
  have triples (e : M.obj) : Triple z i D e ↔ Triple z i U e := by
    unfold Triple
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun n =>
      exists_congr fun w => and_congr (below _) (and_congr_left' (word_congr above n w))
  intro r
  unfold Record
  exact exists_congr fun _ => exists_congr fun n => exists_congr fun l =>
    exists_congr fun a => exists_congr fun b =>
      and_congr (word_congr above n a) (and_congr_left' (word_congr triples l b))

/-- Exact first occurrence in the independently produced semantic
    countable upper record stream. It gives an actual model-internal
    set of unique record codes, not a duplicate-free roster assumption. -/
def First (z i D : M.obj) (j : N M) :=
  ∀ k : N M, k < j → recordAt z i D k ≠ recordAt z i D j

theorem first_code {z i D : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dj : Num A j) :
    IU823FO.D A (fun t => First (z t) (i t) (D t) (j t)) := by
  apply IU823FO.D.allN
  let k := Num.norm (V.last A)
  exact (k.lt dj.up).imp
    (((record_at_code dz.up di.up dd.up k).eq (record_at_code dz.up di.up dd.up dj.up)).neg)

def FirstIndices (z i D : M.obj) :=
  IU311Internal.cut M M.omega (fun j => First z i D (asN M j))

theorem first_indices_read (z i D : M.obj) (j : N M) :
    M.mem j.v (FirstIndices z i D) ↔ First z i D j := by
  unfold FirstIndices
  rw [IU311Internal.mem_cut _
    (first_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))),
    and_iff_right j.ok,asN_v]

theorem actual_first_record_bijection (z i D : M.obj) :
    ∃ g, IU4102.graph g (IU4102.el (FirstIndices z i D)) (Record z i D) ∧
      IU4101.onto g (Record z i D) ∧ IU4101.inj g ∧
      ∀ j : N M, M.mem j.v (FirstIndices z i D) → IU4102.val g j.v (recordAt z i D j) := by
  have h (a : M.obj) (hx : M.mem a (FirstIndices z i D)) :
      Record z i D (recordAt z i D (asN M a)) := (actual_record_range _ _ _ _).mp ⟨_,rfl⟩
  obtain ⟨g,eg⟩ := IU4101RawPayload.built_graph (FirstIndices z i D)
    (record_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))) h
  have total (j : N M) (h : M.mem j.v (FirstIndices z i D)) :
      IU4102.val (IU4101RawPayload.graphSet (FirstIndices z i D)
        (fun x => recordAt z i D (asN M x))) j.v (recordAt z i D j) :=
    (eg _ _).mpr ⟨h,by rw [asN_v]⟩
  refine ⟨_,g,?_,?_,total⟩
  · intro r rr
    obtain ⟨j,e,h⟩ := TraceP.least_exists
      ((V.const r).eq (record_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))))
      ((actual_record_range _ _ _ _).mpr rr)
    have first : First z i D j := fun k hk ke => h k hk (e.trans ke.symm)
    exact ⟨j.v,e.symm ▸ total j ((first_indices_read _ _ _ _).mpr first)⟩
  · intro a b r va vb
    obtain ⟨am,ar⟩ := (eg a r).mp va
    obtain ⟨bm,br⟩ := (eg b r).mp vb
    have pa := (IU311Internal.mem_cut _
      (first_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))) a).mp am
    have pb := (IU311Internal.mem_cut _
      (first_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))) b).mp bm
    let aa : N M := ⟨a,pa.1⟩
    let bb : N M := ⟨b,pb.1⟩
    rw [show asN M a = aa from asN_v aa] at ar
    rw [show asN M b = bb from asN_v bb] at br
    have e : aa = bb := by
      rcases IU823FO.total aa bb with le|lt
      · rcases IU823FO.total bb aa with ge|lt
        · exact anti le ge
        · exact (((first_indices_read z i D bb).mp bm) aa lt (ar.symm.trans br)).elim
      · exact (((first_indices_read z i D aa).mp am) bb lt (br.symm.trans ar)).elim
    exact congrArg N.v e


def blankRecord (m : N M) := M.ordered m.v (M.ordered M.empty M.empty)

theorem blank_record (z i D : M.obj) (m : N M) :
    Record z i D (blankRecord m) := by
  have em (P : M.obj → Prop) : WordOn P (0 : N M) M.empty := by
    refine ⟨?_,fun x hx => (M.empty_spec x hx).elim⟩
    intro x
    exact ⟨fun hx => (M.empty_spec x hx).elim,fun ⟨j,h,_⟩ => (M.empty_spec j h).elim⟩
  exact ⟨m,0,0,_,_,em _,em _,fun j _ h => (lt0 j h).elim,rfl⟩

theorem first_indices_unbounded (z i D : M.obj) :
    IU4101InternalEnumeration.Unbounded (FirstIndices z i D) := by
  intro n
  let H (j : N M) := asN M (IU311Internal.firstCode M (recordAt z i D j))
  have hc : Num (base M) (fun t => H (asN M t)) :=
    Num.norm (IU311Internal.vFirstCodeAll (record_at_code (V.const z) (V.const i) (V.const D)
      (Num.norm (V.root M))))
  let max := stack H n
  let m := S max
  obtain ⟨j,e,min⟩ := TraceP.least_exists
    ((V.const (blankRecord m)).eq (record_at_code (V.const z) (V.const i) (V.const D)
      (Num.norm (V.root M)))) ((actual_record_range _ _ _ _).mpr (blank_record _ _ _ m))
  have first : First z i D j := fun k hk ke => min k hk (e.trans ke.symm)
  refine ⟨j,?_,(first_indices_read _ _ _ _).mpr first⟩
  rcases IU823FO.total n j with l|lt
  · exact l
  · have bd := IU4101LookupBank.stack_traces_bound (f:=H)
      (graph_exists hc) lt
    have em : H j = m := by
      unfold H
      rw [←e,blankRecord,IU311Internal.firstCode_exact,asN_v]
    change H j ≤ max at bd
    rw [em] at bd
    exact ((nlt bd) (next max)).elim

theorem first_indices_code {z i D : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D) :
    V A (fun t => FirstIndices (z t) (i t) (D t)) :=
  IU311Internal.vCut (V.const _) (first_code dz.up di.up dd.up (Num.norm (V.last A)))

def rankedRecordAt (z i D : M.obj) (j : N M) :=
  recordAt z i D (IU4101InternalEnumeration.enum (FirstIndices z i D) j)

theorem ranked_record_at_code {z i D : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dj : Num A j) :
    V A (fun t => rankedRecordAt (z t) (i t) (D t) (j t)) :=
  record_at_code dz di dd (IU4101InternalEnumeration.enum_code (first_indices_code dz di dd) dj)

/-- A genuine internally available bijective roster of all upper
    finite records on the raw physical natural slot type: model-ω
    increasing enumeration of actual first occurrences. Empty records
    with unbounded visible integer header ensure total availability. -/
theorem actual_ranked_upper_roster (z i D : M.obj) :
    ∃ g, IU4102.graph g (IU4102.el M.omega) (Record z i D) ∧
      IU4101.onto g (Record z i D) ∧ IU4101.inj g ∧
      ∀ j : N M, IU4102.val g j.v (rankedRecordAt z i D j) := by
  let R := FirstIndices z i D
  have ub := first_indices_unbounded z i D
  have h (a : M.obj) (_ : M.mem a M.omega) : Record z i D (rankedRecordAt z i D (asN M a)) :=
    (actual_record_range _ _ _ _).mp ⟨_,rfl⟩
  obtain ⟨g,eg⟩ := IU4101RawPayload.built_graph M.omega
    (ranked_record_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))) h
  have val (j : N M) := (eg j.v (rankedRecordAt z i D j)).mpr ⟨j.ok,by rw [asN_v]⟩
  refine ⟨_,g,?_,?_,val⟩
  · intro r rr
    obtain ⟨j,e,h⟩ := TraceP.least_exists
      ((V.const r).eq (record_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M))))
      ((actual_record_range _ _ _ _).mpr rr)
    have first : First z i D j := fun k hk ke => h k hk (e.trans ke.symm)
    obtain ⟨k,ke⟩ := IU4101InternalEnumeration.enum_onto ub ((first_indices_read _ _ _ _).mpr first)
    have en : rankedRecordAt z i D k = r := by rw [rankedRecordAt,ke,←e]
    exact ⟨k.v,en ▸ val k⟩
  · intro a b r va vb
    obtain ⟨am,ar⟩ := (eg a r).mp va
    obtain ⟨bm,br⟩ := (eg b r).mp vb
    let aa : N M := ⟨a,am⟩
    let bb : N M := ⟨b,bm⟩
    let j := IU4101InternalEnumeration.enum R aa
    let k := IU4101InternalEnumeration.enum R bb
    rw [show asN M a = aa from asN_v aa,rankedRecordAt] at ar
    rw [show asN M b = bb from asN_v bb,rankedRecordAt] at br
    change r = recordAt z i D j at ar
    change r = recordAt z i D k at br
    have jf := (first_indices_read _ _ _ _).mp (IU4101InternalEnumeration.enum_mem ub aa)
    have kf := (first_indices_read _ _ _ _).mp (IU4101InternalEnumeration.enum_mem ub bb)
    have e : j = k := by
      rcases IU823FO.total j k with le|lt
      · rcases IU823FO.total k j with ge|lt
        · exact anti le ge
        · exact (kf j lt (ar.symm.trans br)).elim
      · exact (jf k lt (br.symm.trans ar)).elim
    exact congrArg N.v (IU4101InternalEnumeration.enum_injective ub e)

end IU4101FirstSuccessorRecords
