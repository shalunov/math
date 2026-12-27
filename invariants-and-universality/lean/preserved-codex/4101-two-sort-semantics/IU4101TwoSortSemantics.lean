import IU4101TwoSortPhysical

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101TwoSortPhysical IU4101FirstSuccessorAlphabet
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101DenseMixed IU4102.Native IU4101PhysicalTopology Classical
noncomputable section
namespace IU4101TwoSortSemantics
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem domain_unique {a b w : M.obj} (r : IU311Internal.On M a w) (t : IU311Internal.On M b w) :
    a = b := by
  apply M.ext
  intro j
  have m {c d : M.obj} (u : IU311Internal.On M c w) (v : IU311Internal.On M d w) :
      M.mem j c → M.mem j d := by
    intro jc
    obtain ⟨k,kd,e⟩ := (v _).mp ((u _).mpr ⟨j,jc,rfl⟩)
    exact (op_inj e).1 ▸ kd
  exact ⟨m r t,m t r⟩

theorem lower_word_length {z D U : M.obj} {u v : N M}
    (eq : wordAt z D u = wordAt z U v) : lo u = lo v :=
  N.ext (domain_unique (eq ▸ (word_at_is_word z D u).1.1) (word_at_is_word z U v).1.1)

theorem upper_word_length {z i D U : M.obj} {u v : N M}
    (eq : upperWord z i D u = upperWord z i U v) : lo u = lo v :=
  N.ext (domain_unique (eq ▸ (upper_word_spec z i D u).1.1) (upper_word_spec z i U v).1.1)

theorem triple_word_length {z i D U : M.obj} {u v : N M}
    (eq : tripleWord z i D u = tripleWord z i U v) : lo u = lo v :=
  N.ext (domain_unique (eq ▸ (triple_word_spec z i D u).1.1) (triple_word_spec z i U v).1.1)

theorem lower_word_read_eq {z D U : M.obj} {u v j : N M}
    (eq : wordAt z D u = wordAt z U v) (h : j < lo u) :
    (nameAt z D (look u j)).v = (nameAt z U (look v j)).v := by
  have d := (word_at_is_word z D u).2 j.v h
  have e := (word_at_is_word z U v).2 j.v (lower_word_length eq ▸ h)
  rw [eq] at d
  rw [asN_v] at d e
  exact d.symm.trans e

theorem upper_word_read_eq {z i D U : M.obj} {u v j : N M}
    (eq : upperWord z i D u = upperWord z i U v) (h : j < lo u) :
    symbolAt z i D (look u j) = symbolAt z i U (look v j) := by
  have d := (upper_word_spec z i D u).2 j.v h
  have e := (upper_word_spec z i U v).2 j.v (upper_word_length eq ▸ h)
  rw [eq] at d
  rw [asN_v] at d e
  exact d.symm.trans e

theorem triple_word_read_eq {z i D U : M.obj} {u v j : N M}
    (eq : tripleWord z i D u = tripleWord z i U v) (h : j < lo u) :
    tripleAt z i D (look u j) = tripleAt z i U (look v j) := by
  have d := (triple_word_spec z i D u).2 j.v h
  have e := (triple_word_spec z i U v).2 j.v (triple_word_length eq ▸ h)
  rw [eq] at d
  rw [asN_v] at d e
  exact d.symm.trans e

theorem vector_extensional {z D U p : M.obj} {u v : N M}
    (eq : wordAt z D u = wordAt z U v) :
    restriction z D p u = restriction z U p v := by
  have len := lower_word_length eq
  unfold restriction vec
  rw [←len]
  apply congrArg (cp (tag p))
  apply IU4101Dictionary.tab_same
  · exact graph_exists (digit_code (V.const p) (name_at_code (V.const z) (V.const D)
      ((Num.const u).look (Num.norm (V.root M)))).v)
  · exact graph_exists (digit_code (V.const p) (name_at_code (V.const z) (V.const U)
      ((Num.const v).look (Num.norm (V.root M)))).v)
  · intro j h; rw [lower_word_read_eq eq h]

theorem main_extensional {z i D U : M.obj} {u v a b : N M}
    (low : wordAt z D u = wordAt z U v)
    (main : upperWord z i D a = upperWord z i U b) :
    restrictWord z i D u a = restrictWord z i U v b := by
  have len := upper_word_length main
  unfold restrictWord
  rw [←len]
  apply IU4101Dictionary.tab_same
  · exact graph_exists (restriction_code (V.const z) (V.const D)
      (symbol_at_code (V.const z) (V.const i) (V.const D)
        ((Num.const a).look (Num.norm (V.root M)))) (Num.const u))
  · exact graph_exists (restriction_code (V.const z) (V.const U)
      (symbol_at_code (V.const z) (V.const i) (V.const U)
        ((Num.const b).look (Num.norm (V.root M)))) (Num.const v))
  · intro j hj
    rw [upper_word_read_eq main hj]
    exact vector_extensional low

theorem key_places_extensional {z D U : M.obj} {u v a b : N M}
    (low : wordAt z D u = wordAt z U v) (keyeq : (nameAt z D a).v = (nameAt z U b).v) :
    keyPlaces z D u a = keyPlaces z U v b := by
  have len := lower_word_length low
  unfold keyPlaces
  rw [←len]
  have rep (D : M.obj) (u a : N M) :
      Inside (fun j => if nameAt z D a = nameAt z D (look u j) then (1 : N M) else 0) :=
    graph_exists (Num.cond
      (((name_at_code (V.const z) (V.const D) (Num.const a)).v.eq
        (name_at_code (V.const z) (V.const D) ((Num.const u).look (Num.norm (V.root M)))).v).congr
          (fun _ => ⟨Real.ext,congrArg Real.v⟩)) (Num.const 1) (Num.const 0))
  apply IU4101Dictionary.tab_same (rep D u a) (rep U v b)
  intro j h
  have w : nameAt z D a = nameAt z U b := Real.ext keyeq
  have t := Real.ext (lower_word_read_eq low h)
  rw [w,t]

theorem triple_extensional {z i D U : M.obj} {u v a b : N M}
    (low : wordAt z D u = wordAt z U v)
    (eq : tripleAt z i D a = tripleAt z i U b) :
    restrTriple z i D u a = restrTriple z i U v b := by
  obtain ⟨keyeq,t⟩ := op_inj eq
  obtain ⟨stamp,word⟩ := op_inj t
  unfold restrTriple
  rw [key_places_extensional low keyeq,N.ext stamp,main_extensional low word]


theorem trace_extensional {z i D U : M.obj} {u v a b : N M}
    (low : wordAt z D u = wordAt z U v)
    (triple : tripleWord z i D a = tripleWord z i U b) :
    trace z i D u a = trace z i U v b := by
  unfold trace
  rw [low,triple,lower_word_length low,triple_word_length triple]

theorem traces_extensional {z i D U : M.obj} {u v a b : N M}
    (low : wordAt z D u = wordAt z U v)
    (triple : tripleWord z i D a = tripleWord z i U b) :
    restrictedTriples z i D u a = restrictedTriples z i U v b := by
  let t := trace z i D u a
  let s := trace z i U v b
  have eq : t = s := trace_extensional low triple
  have lt : lo t = lo s := congrArg lo eq
  have inside (D : M.obj) (w p t : N M) :
      Inside (fun j => restrTriple z i D w (look p (lo (look t j)))) :=
    graph_exists (restr_triple_code (V.const z) (V.const i) (V.const D) (Num.const w)
      ((Num.const p).look (((Num.const t).look (Num.norm (V.root M))).lo)))
  unfold restrictedTriples
  change tab (lo t) _ = tab (lo s) _
  rw [←lt]
  apply IU4101Dictionary.tab_same (inside D u a t) (inside U v b s)
  intro j jh
  let k := lo (look t j)
  have e' : IU4101SingleMatching.Meets t k (hi (look t j)) :=
    ⟨j,jh,(pair_split (look t j)).symm⟩
  have ka := ((trace_exact z i D u a k (hi (look t j))).mp e').1
  rw [←eq]
  exact triple_extensional low (triple_word_read_eq triple ka)

theorem restriction_record_extensional {z i D U : M.obj} {u v a b : N M}
    (low : wordAt z D u = wordAt z U v)
    (same : packedRecord z i D a = packedRecord z i U b) :
    restrictRecord z i D u a = restrictRecord z i U v b := by
  obtain ⟨stamp,words⟩ := op_inj same
  obtain ⟨main,triple⟩ := op_inj words
  unfold restrictRecord
  rw [N.ext stamp,main_extensional low main,traces_extensional low triple]

/-- The actual finite bit index depends on values and ordered record
    data, not their source occurrence numbers. This works across
    differently enumerated raw inputs, including repeated raw names. -/
theorem edge_index_extensional {z i D U p K : M.obj} (raw : IU311Internal.Raw M p K)
    (rank u v a b : N M)
    (bottom : outputAt p z D u = outputAt p z U v)
    (above : packedRecord z i D a = packedRecord z i U b) :
    edgeIndex z i D rank u a = edgeIndex z i U rank v b := by
  obtain ⟨m,n,word⟩ := payload_readback raw (word_at_is_word z D (hi u)).1
    (word_at_is_word z U (hi v)).1 bottom
  have top := N.ext (op_inj above).1
  unfold edgeIndex
  rw [m,n,top,restriction_record_extensional word above]


def LowerComplete (p z D : M.obj) (lower : Fn M) :=
  ∀ v, (∃ j : N M, v = outputAt p z D (lower j)) ↔ PrintedRecord p z D v

def UpperComplete (z i D : M.obj) (upper : Fn M) :=
  ∀ v, (∃ j : N M, v = packedRecord z i D (upper j)) ↔ Record z i D v

theorem packed_of_valid_first_index (z i D : M.obj) {j : N M}
    (fj : M.mem j.v (FirstIndices z i D)) : IU4101FirstSuccessorRecords.Valid z i D j := by
  by_cases valid : IU4101FirstSuccessorRecords.Valid z i D j
  · exact valid
  · have first := (first_indices_read _ _ _ _).mp fj
    have cp0 : cp (0 : N M) 0 = 0 := by simp [cp]
    have hi_zero : hi (0 : N M) = 0 := by simpa only [cp0] using hi_cp (M:=M) 0 0
    have v0 : IU4101FirstSuccessorRecords.Valid z i D 0 := by
      unfold IU4101FirstSuccessorRecords.Valid
      rw [hi_zero,hi_zero,lo_zero]
      exact fun j _ h => (lt0 j h).elim
    have blank : recordAt z i D j = recordAt z i D 0 := by
      unfold recordAt
      rw [ite_eq_right valid,ite_eq_left v0]
      have es : tab (0 : N M) (fun _ => (0 : N M)) = 0 := by
        unfold tab stack
        rw [iter_zero _ (s:=fun _ v => cp 0 v) (fun _ w => (Num.const 0).cp w)]
        exact cp0
      rw [es,cp0,cp0]
    rcases casesN j with rfl|⟨k,rfl⟩
    · exact v0
    · exact (first 0 (ltS.mpr (zle _)) blank.symm).elim

theorem canonical_upper_complete (z i D : M.obj) :
    UpperComplete z i D (fun j => IU4101InternalEnumeration.enum (FirstIndices z i D) j) := by
  obtain ⟨g,gg,onto,_,re⟩ := actual_ranked_upper_roster z i D
  have rd (j : N M) :
      rankedRecordAt z i D j =
        packedRecord z i D (IU4101InternalEnumeration.enum (FirstIndices z i D) j) := by
    unfold rankedRecordAt recordAt
    rw [ite_eq_left (packed_of_valid_first_index z i D
      (IU4101InternalEnumeration.enum_mem (first_indices_unbounded z i D) j))]
  intro v
  constructor
  · rintro ⟨j,e⟩
    exact (e.trans (rd j).symm).symm ▸ (IU4103.typed gg (re j)).2
  · intro rr
    obtain ⟨a,av⟩ := onto v rr
    let j : N M := ⟨a,(IU4103.typed gg av).1⟩
    exact ⟨j,(IU4103.unique gg av (re j)).trans (rd j)⟩


theorem render_edge_mem {P : RawPlan M} {z s p x base : M.obj} (rank : N M) (table : Real M)
    {lower upper : Fn M} (lo : Inside lower) (up : Inside upper) (sa : M.mem s P.a) (j k : N M) :
    M.mem k.v (read M (read M (render P.a z s p x base rank table lower upper) s) j.v) ↔
      Edge z s x rank table (upper j) (lower k) := by
  unfold render
  rw [patch_read_same sa]
  exact (mask_bank_good z s x rank table lo up).2 _ _

theorem lower_record_sets_same {P : RawPlan M} {Y z D U p K : M.obj}
    (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (ux : M.mem U P.X)
    (agree : IU4101ZeroPrefix.SameRoster z D U) :
    ∀ v, PrintedRecord p z D v ↔ PrintedRecord p z U v := by
  have letEq := (IU4101ZeroPrefix.letters_iff_same_roster P hy za zv dx ux).mpr agree
  intro v
  exact (output_range p z D v).symm.trans
    (((same_range_iff_same_letters raw).mpr letEq v).trans (output_range p z U v))

/-- On the genuine two-sort record compiler, arbitrary complete
    re-enumerations preserve agreement through the second cut. This
    proof is pointwise on the original physical evaluated mask-family
    relation, not an asserted Borel or dense reindexing. -/
theorem render_preserves_second {P : RawPlan M}
    {Y z s p K D U baseD baseU : M.obj} (rank : N M) (table : Real M)
    {loD upD loU upU : Fn M}
    (ld : Inside loD) (ud : Inside upD) (lu : Inside loU) (uu : Inside upU)
    (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (sa : M.mem s P.a) (zv : IU4102.void z) (one : IU4102.succ z s)
    (dx : M.mem D P.X) (ux : M.mem U P.X)
    (bd : M.mem baseD P.X) (bu : M.mem baseU P.X)
    (clD : LowerComplete p z D loD) (clU : LowerComplete p z U loU)
    (cuD : UpperComplete z s D upD) (cuU : UpperComplete z s U upU)
    (same : IU4101ZeroPrefix.SameRoster z D U) (sf : IU4101SuccessorPrefix.SameMaskFamily z s D U) :
    let y := render P.a z s p D baseD rank table loD upD
    let v := render P.a z s p U baseU rank table loU upU
    IU4101ZeroPrefix.SameRoster z y v ∧ IU4101SuccessorPrefix.SameMaskFamily z s y v := by
  have tr (D U baseD baseU : M.obj) {loD upD loU upU : Fn M}
      (ld : Inside loD) (ud : Inside upD) (lu : Inside loU) (uu : Inside upU)
      (dx : M.mem D P.X) (ux : M.mem U P.X) (bd : M.mem baseD P.X) (bu : M.mem baseU P.X)
      (clD : LowerComplete p z D loD) (clU : LowerComplete p z U loU)
      (cuD : UpperComplete z s D upD) (cuU : UpperComplete z s U upU)
      (same : IU4101ZeroPrefix.SameRoster z D U) (sf : IU4101SuccessorPrefix.SameMaskFamily z s D U) :
      let y := render P.a z s p D baseD rank table loD upD
      let v := render P.a z s p U baseU rank table loU upU
      (∀ r, IU4101ZeroPrefix.RosterRange z y r → IU4101ZeroPrefix.RosterRange z v r) ∧
      (∀ S₀, IU4101SuccessorPrefix.ActualMaskAt s y S₀ →
        ∃ T, IU4101SuccessorPrefix.ActualMaskAt s v T ∧
          ∀ a, IU4101SuccessorPrefix.SelectedRange z y S₀ a ↔ IU4101SuccessorPrefix.SelectedRange z v T a) := by
    let y := render P.a z s p D baseD rank table loD upD
    let v := render P.a z s p U baseU rank table loU upU
    have ay := render_actual (x:=D) rank table ld ud raw za sa zv one bd
    have av := render_actual (x:=U) rank table lu uu raw za sa zv one bu
    have l := lower_record_sets_same raw hy za zv dx ux same
    have iseq := (symbol_alphabet_exact hy za zv dx ux).mpr ⟨same,sf⟩
    have aeq : Alphabet z s D = Alphabet z s U :=
      M.ext _ _ fun e => (alphabet_members _ _ _ _).trans ((iseq e).trans (alphabet_members _ _ _ _).symm)
    have u := record_family_exact aeq
    have move (k : N M) : ∃ k' : N M,
        outputAt p z D (loD k) = outputAt p z U (loU k') ∧
        read M (read M y z) k.v = read M (read M v z) k'.v := by
      let a := outputAt p z D (loD k)
      obtain ⟨k',matchEq⟩ := (clU a).mpr ((l a).mp ((clD a).mp ⟨k,rfl⟩))
      let f := IU4101ZeroPrefix.physical_zero_roster za zv ay.1
      let g := IU4101ZeroPrefix.physical_zero_roster za zv av.1
      have a' := (IU4103.typed f (legal_read_old f k.ok)).2
      have b' := (IU4103.typed g (legal_read_old g k'.ok)).2
      exact ⟨k',matchEq,IU4101ZeroPrefix.zero_encode_inj P.H hy a' b'
        (Real.ext ((ay.2.1 k).trans (matchEq.trans (av.2.1 k').symm)))⟩
    have antiMove (k' : N M) : ∃ k : N M,
        outputAt p z D (loD k) = outputAt p z U (loU k') ∧
        read M (read M y z) k.v = read M (read M v z) k'.v := by
      let a := outputAt p z U (loU k')
      obtain ⟨k,matchEq⟩ := (clD a).mpr ((l a).mpr ((clU a).mp ⟨k',rfl⟩))
      let f := IU4101ZeroPrefix.physical_zero_roster za zv ay.1
      let g := IU4101ZeroPrefix.physical_zero_roster za zv av.1
      have a' := (IU4103.typed f (legal_read_old f k.ok)).2
      have b' := (IU4103.typed g (legal_read_old g k'.ok)).2
      exact ⟨k,matchEq.symm,IU4101ZeroPrefix.zero_encode_inj P.H hy a' b'
        (Real.ext ((ay.2.1 k).trans (matchEq.symm.trans (av.2.1 k').symm)))⟩
    refine ⟨?_,?_⟩
    · rintro r ⟨k,rfl⟩
      obtain ⟨k',_,e⟩ := move k
      exact ⟨k',e⟩
    · rintro S₀ ⟨j,rfl⟩
      let datum := packedRecord z s D (upD j)
      obtain ⟨j',h⟩ := (cuU datum).mpr ((u datum).mp ((cuD datum).mp ⟨j,rfl⟩))
      refine ⟨_,⟨j',rfl⟩,fun a => ?_⟩
      have m (k k' : N M) (e : outputAt p z D (loD k) = outputAt p z U (loU k')) :
          M.mem k.v (read M (read M y s) j.v) ↔ M.mem k'.v (read M (read M v s) j'.v) := by
        refine (render_edge_mem rank table ld ud sa _ _).trans (Iff.trans ?_
          (render_edge_mem rank table lu uu sa _ _).symm)
        unfold Edge
        rw [edge_index_extensional raw rank _ _ _ _ e h]
      constructor
      · rintro ⟨k,mem,e⟩
        obtain ⟨k',low,ee⟩ := move k
        exact ⟨k',(m _ _ low).mp mem,e.trans ee⟩
      · rintro ⟨k',mem,e⟩
        obtain ⟨k,low,ee⟩ := antiMove k'
        exact ⟨k,(m _ _ low).mpr mem,e.trans ee.symm⟩
  have a := tr D U baseD baseU ld ud lu uu dx ux bd bu clD clU cuD cuU same sf
  have b := tr U D baseU baseD lu uu ld ud ux dx bu bd clU clD cuU cuD
    (fun v => (same v).symm) ⟨sf.2,sf.1⟩
  exact ⟨fun v => ⟨a.1 v,b.1 v⟩,a.2,b.2⟩

end IU4101TwoSortSemantics
