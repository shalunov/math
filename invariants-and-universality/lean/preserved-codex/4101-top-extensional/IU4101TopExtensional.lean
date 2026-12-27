import IU4101MiddleExtensional
import IU4101ThirdTopPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101TwoSortStage IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdRecords IU4101ThirdProfile IU4101ThirdAlphabet
open IU4101FirstSuccessorRestriction IU4101ThirdRestriction IU4101TwoSortSemantics
open IU4101ChartLift IU4101BottomBoard IU4101DenseMixed IU4101PhysicalTopology IU4101MiddleLabel IU4101MiddleExtensional IU4101ThirdTopPlacement Classical
noncomputable section
namespace IU4101TopExtensional
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem upper2_length {z i j D U : M.obj} {a b : N M}
    (h : upperWord2 z i j D a = upperWord2 z i j U b) : lo a = lo b :=
  N.ext (domain_unique (h ▸ (upper2_spec z i j D a).1.1) (upper2_spec z i j U b).1.1)

theorem triples2_length {z i j D U : M.obj} {a b : N M}
    (h : tripleWord2 z i j D a = tripleWord2 z i j U b) : lo a = lo b :=
  N.ext (domain_unique (h ▸ (triple_word2_spec z i j D a).1.1) (triple_word2_spec z i j U b).1.1)

theorem upper2_read_eq {z i j D U : M.obj} {a b k : N M}
    (h : upperWord2 z i j D a = upperWord2 z i j U b) (kh : k < lo a) :
    symbol2At z i j D (look a k) = symbol2At z i j U (look b k) := by
  have d := (upper2_spec z i j D a).2 k.v kh
  have e := (upper2_spec z i j U b).2 k.v (upper2_length h ▸ kh)
  rw [h] at d
  rw [asN_v] at d e
  exact d.symm.trans e

theorem triples2_read_eq {z i j D U : M.obj} {a b k : N M}
    (h : tripleWord2 z i j D a = tripleWord2 z i j U b) (kh : k < lo a) :
    triple2At z i j D (look a k) = triple2At z i j U (look b k) := by
  have d := (triple_word2_spec z i j D a).2 k.v kh
  have e := (triple_word2_spec z i j U b).2 k.v (triples2_length h ▸ kh)
  rw [h] at d
  rw [asN_v] at d e
  exact d.symm.trans e

theorem restriction2_cross {z i D U p : M.obj} {u v : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v) :
    restrictLetter2 z i D p u = restrictLetter2 z i U p v := by
  unfold restrictLetter2 vec2
  rw [← h.1]
  apply congrArg (cp (tag p))
  have inside (D : M.obj) (u : N M) :
      Inside (fun k => rank2Digit p (symbolAt z i D (look u k))) :=
    graph_exists (rank2_digit_code (V.const p)
      (symbol_at_code (V.const z) (V.const i) (V.const D)
        ((Num.const u).look (Num.norm (V.root M)))))
  apply IU4101Dictionary.tab_same (inside D u) (inside U v)
  intro k kh
  rw [h.2 k kh]

theorem word2_cross {z i j D U : M.obj} {u v a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v)
    (w : upperWord2 z i j D a = upperWord2 z i j U b) :
    restrictWord2 z i j D u a = restrictWord2 z i j U v b := by
  have lt := upper2_length w
  unfold restrictWord2
  rw [←lt]
  have inside (D : M.obj) (u a : N M) :
      Inside (fun k => restrictLetter2 z i D (symbol2At z i j D (look a k)) u) :=
    graph_exists (restrict_letter2_code (V.const z) (V.const i) (V.const D)
      (symbol2_at_code (V.const z) (V.const i) (V.const j) (V.const D)
        ((Num.const a).look (Num.norm (V.root M)))) (Num.const u))
  apply IU4101Dictionary.tab_same (inside D u a) (inside U v b)
  intro k kh
  rw [upper2_read_eq w kh]
  exact restriction2_cross h

theorem key_places2_cross {z i D U : M.obj} {u v a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v)
    (keyeq : symbolAt z i D a = symbolAt z i U b) :
    keyPlaces2 z i D u a = keyPlaces2 z i U v b := by
  unfold keyPlaces2
  rw [←h.1]
  have inside (D : M.obj) (u a : N M) :
      Inside (fun k => if symbolAt z i D a = symbolAt z i D (look u k) then (1 : N M) else 0) :=
    graph_exists (Num.cond ((V.const (symbolAt z i D a)).eq
      (symbol_at_code (V.const z) (V.const i) (V.const D) ((Num.const u).look (Num.norm (V.root M)))))
      (Num.const 1) (Num.const 0))
  apply IU4101Dictionary.tab_same (inside D u a) (inside U v b)
  intro k kh
  rw [keyeq,h.2 k kh]

theorem triple2_cross {z i j D U : M.obj} {u v a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v)
    (t : triple2At z i j D a = triple2At z i j U b) :
    restrTriple2 z i j D u a = restrTriple2 z i j U v b := by
  obtain ⟨key,block⟩ := op_inj t
  obtain ⟨stamp,w⟩ := op_inj block
  unfold restrTriple2
  rw [key_places2_cross h key,N.ext stamp,word2_cross h w]

theorem trace2_cross {z i j D U : M.obj} {u v a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v)
    (t : tripleWord2 z i j D a = tripleWord2 z i j U b) :
    trace2 z i j D u a = trace2 z i j U v b := by
  unfold trace2
  rw [upper_eq_of_semantic h,t,h.1,triples2_length t]

theorem traces2_cross {z i j D U : M.obj} {u v a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v)
    (t : tripleWord2 z i j D a = tripleWord2 z i j U b) :
    restrTriples2 z i j D u a = restrTriples2 z i j U v b := by
  let p := trace2 z i j D u a
  let q := trace2 z i j U v b
  have hpq : p = q := trace2_cross h t
  have lp : lo p = lo q := congrArg lo hpq
  have inside (D : M.obj) (w a s : N M) :
      Inside (fun k => restrTriple2 z i j D w (look a (lo (look s k)))) :=
    graph_exists (restr_triple2_code (V.const z) (V.const i) (V.const j) (V.const D) (Num.const w)
      ((Num.const a).look (((Num.const s).look (Num.norm (V.root M))).lo)))
  unfold restrTriples2
  change tab (lo p) _ = tab (lo q) _
  rw [←lp]
  apply IU4101Dictionary.tab_same (inside D u a p) (inside U v b q)
  intro k kh
  let d := lo (look p k)
  have o : IU4101SingleMatching.Meets p d (hi (look p k)) :=
    ⟨k,kh,(pair_split (look p k)).symm⟩
  have dh := ((trace2_exact z i j D u a d (hi (look p k))).mp o).1
  rw [←hpq]
  exact triple2_cross h (triples2_read_eq t dh)

theorem restrict_record2_cross {z i j D U : M.obj} {u v a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) u v)
    (t : packed2 z i j D a = packed2 z i j U b) :
    restrictRecord2 z i j D u a = restrictRecord2 z i j U v b := by
  obtain ⟨stamp,block⟩ := op_inj t
  obtain ⟨w,ts⟩ := op_inj block
  unfold restrictRecord2
  rw [N.ext stamp,word2_cross h w,traces2_cross h ts]

/-- The real third-cut bit address depends only on the two semantic
    endpoint values, even when the source occurrences use different
    raw rank-one or rank-two numbering. -/
theorem edge_index2_extensional {z i j D U : M.obj} (rank u v a b : N M)
    (h : packedRecord z i D u = packedRecord z i U v)
    (t : packed2 z i j D a = packed2 z i j U b) :
    edgeIndex2 z i j D rank u a = edgeIndex2 z i j U rank v b := by
  obtain ⟨lab,low⟩ := middle_cross h
  unfold edgeIndex2
  rw [N.ext (op_inj h).1,lab,N.ext (op_inj t).1,restrict_record2_cross low t]

end IU4101TopExtensional
