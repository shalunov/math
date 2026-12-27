import IU4101TwoSortSemantics

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101FirstSuccessorObservation
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101SuccessorPrefix IU4101ZeroPrefix
open IU4101TwoSortPhysical IU4101TwoSortSemantics IU4101RawPayload IU4101FirstSuccessorRestriction IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortSeparation
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def RelocatedMask (z D U S : M.obj) :=
  IU311Internal.cut M M.omega (fun j => SelectedRange z U S (read M (read M D z) j))

theorem selected_range_code {z D S x : Γ → M.obj}
    (dz : V A z) (dd : V A D) (ds : V A S) (dx : V A x) :
    IU823FO.D A (fun t => SelectedRange (z t) (D t) (S t) (x t)) := by
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  exact (j.v.mem ds.up).and (dx.up.eq ((dd.up.rd dz.up).rd j.v))

theorem relocated_mask_code {z D U S : Γ → M.obj} (dz : V A z) (dd : V A D) (du : V A U) (ds : V A S) :
    V A (fun t => RelocatedMask (z t) (D t) (U t) (S t)) :=
  IU311Internal.vCut (V.const _) (selected_range_code dz.up du.up ds.up ((dd.up.rd dz.up).rd (V.last A)))

theorem relocated_mask_read (z D U S j : M.obj) :
    M.mem j (RelocatedMask z D U S) ↔ M.mem j M.omega ∧
      SelectedRange z U S (read M (read M D z) j) :=
  IU311Internal.mem_cut _ (selected_range_code (V.const z) (V.const U) (V.const S)
    (((V.const D).rd (V.const z)).rd (V.root M))) j

theorem relocated_mask_exact {z D U S x : M.obj} (h : SameRoster z D U) :
    SelectedRange z D (RelocatedMask z D U S) x ↔ SelectedRange z U S x := by
  constructor
  · rintro ⟨j,jm,rfl⟩
    exact ((relocated_mask_read _ _ _ _ _).mp jm).2
  · intro xS
    obtain ⟨j,e⟩ := (h x).mpr (let ⟨k,_,r⟩ := xS; ⟨k,r⟩)
    exact ⟨j,(relocated_mask_read _ _ _ _ _).mpr ⟨j.ok,e ▸ xS⟩,e⟩

def MergeRow (z i D U : M.obj) (j : N M) :=
  if lo j = 0 then read M (read M D i) (hi j).v
  else RelocatedMask z D U (read M (read M U i) (hi j).v)

theorem merge_row_code {z i D U : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (du : V A U) (dj : Num A j) :
    V A (fun t => MergeRow (z t) (i t) (D t) (U t) (j t)) :=
  V.ite (dj.lo.eq (Num.const 0)) ((dd.rd di).rd dj.hi.v)
    (relocated_mask_code dz dd du ((du.rd di).rd dj.hi.v))

def MergeBank (z i D U : M.obj) :=
  graphSet M.omega (fun j => MergeRow z i D U (asN M j))

theorem merge_bank_good {P : RawPlan M} {z i D U : M.obj}
    (ia : M.mem i P.a) (si : IU4102.succ z i) (dx : M.mem D P.X) :
    IU4102.graph (MergeBank z i D U) (IU4102.el M.omega) (fun S => IU4102.sub S M.omega) ∧
    ∀ j : N M, IU4102.val (MergeBank z i D U) j.v (MergeRow z i D U j) := by
  have d := (P.raw _).mp dx
  let m := d.successor i z _ (legal_read_old d.family ia) si
  have subset (j : M.obj) (_ : M.mem j M.omega) : IU4102.sub (MergeRow z i D U (asN M j)) M.omega := by
    unfold MergeRow
    split
    · exact (IU4103.typed m (legal_read_old m (hi (asN M j)).ok)).2
    · exact fun k h => ((relocated_mask_read _ _ _ _ _).mp h).1
  obtain ⟨g,eq⟩ := built_graph M.omega (P:=fun S => IU4102.sub S M.omega)
    (merge_row_code (V.const z) (V.const i) (V.const D) (V.const U) (Num.norm (V.root M))) subset
  exact ⟨g,fun j => (eq _ _).mpr ⟨j.ok,by rw [asN_v]⟩⟩

def Merge (P : RawPlan M) (z i D U : M.obj) :=
  patch P.a i D (MergeBank z i D U)

theorem merge_actual (P : RawPlan M) {z i D U : M.obj} (ia : M.mem i P.a)
    (za : M.mem z P.a) (zv : IU4102.void z) (si : IU4102.succ z i) (dx : M.mem D P.X) :
    M.mem (Merge P z i D U) P.X ∧ read M (Merge P z i D U) z = read M D z ∧
    ∀ j : N M, read M (read M (Merge P z i D U) i) j.v = MergeRow z i D U j := by
  have bank := merge_bank_good (U:=U) ia si dx
  have raw := (P.raw _).mp dx
  have d : z ≠ i := fun e => zv z ((e.symm ▸ si z).mpr (.inr rfl))
  refine ⟨(P.raw _).mpr (patch_successor_raw raw si bank.1),patch_read_other za d,fun j => ?_⟩
  unfold Merge
  rw [patch_read_same ia,read_old bank.1 (bank.2 j)]


theorem symbol_mono_of_masks {P : RawPlan M} {Y z i D U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (ux : M.mem U P.X)
    (same : SameRoster z D U)
    (move : ∀ S, ActualMaskAt i D S →
      ∃ T, ActualMaskAt i U T ∧ ∀ x, SelectedRange z D S x ↔ SelectedRange z U T x) :
    ∀ e, Symbol z i D e → Symbol z i U e := by
  have eq := (letters_iff_same_roster P hy za zv dx ux).mpr same
  rintro e (rfl|⟨x,h,rfl⟩|⟨S,h,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl ⟨x,(eq x).mp h,rfl⟩)
  · obtain ⟨T,hT,s⟩ := move S h
    exact actual_exact.mpr ⟨T,hT,(selected_letter_set_exact hy za zv dx ux).mpr s⟩

theorem record_mono {z i D U : M.obj} (move : ∀ e, Symbol z i D e → Symbol z i U e) :
    ∀ x, Record z i D x → Record z i U x := by
  have names (e : M.obj) (h : letters z D e) := marker_exact.mp (move _ (marker_exact.mpr h))
  have triple (x : M.obj) : Triple z i D x → Triple z i U x := by
    rintro ⟨k,t,n,w,ka,⟨dom,word⟩,rfl⟩
    exact ⟨k,t,n,w,names _ ka,⟨dom,fun j jn => move _ (word j jn)⟩,rfl⟩
  rintro x ⟨m,n,l,a,b,⟨ad,aw⟩,⟨bd,bw⟩,di,rfl⟩
  exact ⟨m,n,l,a,b,⟨ad,fun j h => move _ (aw j h)⟩,⟨bd,fun j h => triple _ (bw j h)⟩,di,rfl⟩

theorem merge_includes (P : RawPlan M) {Y z i D U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z) (si : IU4102.succ z i)
    (dx : M.mem D P.X) (ux : M.mem U P.X) (bot : SameRoster z D U) :
    let W := Merge P z i D U
    M.mem W P.X ∧ SameRoster z D W ∧ SameRoster z U W ∧
    (∀ a, Record z i D a → Record z i W a) ∧ (∀ a, Record z i U a → Record z i W a) := by
  let W := Merge P z i D U
  have mt := merge_actual P (U:=U) ia za zv si dx
  have dw : SameRoster z D W := by
    intro r
    unfold RosterRange
    rw [mt.2.1]
  have uw : SameRoster z U W := fun x => (bot x).symm.trans (dw x)
  refine ⟨mt.1,dw,uw,record_mono (symbol_mono_of_masks hy za zv dx mt.1 dw ?_),
    record_mono (symbol_mono_of_masks hy za zv ux mt.1 uw ?_)⟩
  · rintro S ⟨k,rfl⟩
    let j := cp 0 k
    have eq : read M (read M W i) j.v = read M (read M D i) k.v := by
      rw [mt.2.2 j]
      simp [j,MergeRow]
    refine ⟨_,⟨j,rfl⟩,fun x => ?_⟩
    rw [eq,SelectedRange,SelectedRange,mt.2.1]
  · rintro S ⟨k,rfl⟩
    let j := cp 1 k
    have eq : read M (read M W i) j.v =
        RelocatedMask z D U (read M (read M U i) k.v) := by
      rw [mt.2.2 j]
      simp [j,MergeRow,nz]
    refine ⟨_,⟨j,rfl⟩,fun x => ?_⟩
    rw [eq]
    have e := relocated_mask_exact (S:=read M (read M U i) k.v) (x:=x) bot
    unfold SelectedRange at e ⊢
    rw [mt.2.1]
    exact e.symm

def pairDemand (a b : N M) :=
  tab (S (1 : N M)) (fun j => if j = 0 then cp a 0 else cp b 1)

theorem pair_demand_len (a b : N M) : lo (pairDemand a b) = S (1 : N M) := lo_tab _ _

theorem pair_demand_read (a b : N M) {j : N M} (h : j < S (1 : N M)) :
    look (pairDemand a b) j = if j = 0 then cp a 0 else cp b 1 := by
  exact look_tab (graph_exists (Num.cond ((Num.norm (V.root M)).eq (Num.const 0))
    (Num.const (cp a 0)) (Num.const (cp b 1)))) h

theorem two_cases {j : N M} (h : j < S (1 : N M)) : j = 0 ∨ j = 1 := by
  rcases ltS.mp h with e|l
  · exact .inr e
  · have le := ltS.mp (show j < S (0 : N M) from l)
    exact .inl (anti le (zle _))

theorem actual_two_packed_distinct_lower {z i D : M.obj} {r : Real M}
    (arm : IU4101DualSuccessorPlacement.LowerArm r)
    {a b : N M} (neq : packedRecord z i D a ≠ packedRecord z i D b) (rank : N M) :
    ∃ n m : N M,
      bit r (edgeIndex z i D rank (IU4101DualSuccessorPlacement.lowerCandidate n m) a) = 0 ∧
      bit r (edgeIndex z i D rank (IU4101DualSuccessorPlacement.lowerCandidate n m) b) = 1 := by
  let w := pairDemand a b
  have j0 : (0 : N M) < lo w := by
    rw [pair_demand_len]; exact IU823FO.trans (next _) (next _)
  have j1 : (1 : N M) < lo w := by rw [pair_demand_len]; exact next _
  obtain ⟨n,m,_,_,_,actual⟩ := arm z i D rank w 0 0 (by
    intro j k jh kh ne
    rw [pair_demand_len] at jh kh
    rcases two_cases jh with rfl|rfl <;> rcases two_cases kh with rfl|rfl
    · exact (ne rfl).elim
    · unfold IU4101DualSuccessorPlacement.upperRecord
      rw [pair_demand_read a b jh,pair_demand_read a b kh]
      simpa [nz] using neq
    · unfold IU4101DualSuccessorPlacement.upperRecord
      rw [pair_demand_read a b jh,pair_demand_read a b kh]
      simpa [nz,ne_comm] using neq
    · exact (ne rfl).elim)
  refine ⟨n,m,?_,?_⟩
  · have h := actual _ j0
    unfold IU4101DualSuccessorPlacement.upperRecord at h
    rw [pair_demand_read a b (by rw [←pair_demand_len] ; exact j0)] at h
    simpa [IU823FO.bool] using h
  · have h := actual _ j1
    unfold IU4101DualSuccessorPlacement.upperRecord at h
    rw [pair_demand_read a b (by rw [←pair_demand_len] ; exact j1)] at h
    simpa [IU823FO.bool,nz] using h


theorem complete_renders_separate_upper {P : RawPlan M}
    {Y z s p K D U baseD baseU : M.obj} (rank : N M) {table : Real M}
    (arm : IU4101DualSuccessorPlacement.LowerArm table)
    {loD upD loU upU : Fn M}
    (ld : Inside loD) (ud : Inside upD) (lu : Inside loU) (uu : Inside upU)
    (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (sa : M.mem s P.a) (zv : IU4102.void z) (one : IU4102.succ z s)
    (dx : M.mem D P.X) (ux : M.mem U P.X)
    (bd : M.mem baseD P.X) (bu : M.mem baseU P.X)
    (clD : LowerComplete p z D loD) (clU : LowerComplete p z U loU)
    (cuD : UpperComplete z s D upD) (cuU : UpperComplete z s U upU)
    (bottom : SameRoster z D U) {j k : N M}
    (neq : packedRecord z s D (upD j) ≠ packedRecord z s U (upU k)) :
    let y := render P.a z s p D baseD rank table loD upD
    let v := render P.a z s p U baseU rank table loU upU
    ¬ (∀ a, SelectedRange z y (read M (read M y s) j.v) a ↔
      SelectedRange z v (read M (read M v s) k.v) a) := by
  let W := Merge P z s D U
  let y := render P.a z s p D baseD rank table loD upD
  let v := render P.a z s p U baseU rank table loU upU
  have dy := render_actual (x:=D) rank table ld ud raw za sa zv one bd
  have dv := render_actual (x:=U) rank table lu uu raw za sa zv one bu
  obtain ⟨wx,dw,uw,dm,um⟩ := merge_includes P hy za sa zv one dx ux bottom
  obtain ⟨a,_,pa⟩ := every_record_is_packed (dm _ ((cuD _).mp ⟨j,rfl⟩))
  obtain ⟨b,_,pb⟩ := every_record_is_packed (um _ ((cuU _).mp ⟨k,rfl⟩))
  have ab : packedRecord z s W a ≠ packedRecord z s W b := by rwa [←pa,←pb]
  obtain ⟨n,m,notEdge,isEdge⟩ := actual_two_packed_distinct_lower arm ab rank
  let lc := IU4101DualSuccessorPlacement.lowerCandidate n m
  let lval := outputAt p z W lc
  have lp : PrintedRecord p z W lval := IU4101DualSuccessorPlacement.lower_candidate_record _ _ _ _ _
  obtain ⟨q,dq⟩ := (clD _).mpr ((lower_record_sets_same raw hy za zv dx wx dw _).mpr lp)
  obtain ⟨t,ut⟩ := (clU _).mpr ((lower_record_sets_same raw hy za zv ux wx uw _).mpr lp)
  have neD : bit table (edgeIndex z s D rank (loD q) (upD j)) = 0 := by
    rw [edge_index_extensional raw rank _ _ _ _ dq.symm pa]
    exact notEdge
  have yesU : bit table (edgeIndex z s U rank (loU t) (upU k)) = 1 := by
    rw [edge_index_extensional raw rank _ _ _ _ ut.symm pb]
    exact isEdge
  have gotU : M.mem t.v (read M (read M v s) k.v) :=
    (render_edge_mem (P:=P) (p:=p) (x:=U) (base:=baseU) rank table lu uu sa _ _).mpr yesU
  change ¬ (∀ a, SelectedRange z y (read M (read M y s) j.v) a ↔
    SelectedRange z v (read M (read M v s) k.v) a)
  intro eq
  let val := read M (read M v z) t.v
  obtain ⟨q',hit,hv⟩ := (eq val).mpr ⟨t,gotU,rfl⟩
  have eqbot : outputAt p z D (loD q') = outputAt p z D (loD q) := by
    have rw' := (congrArg (fun x => (IU4101ProductRows.zeroEncode x).v) hv)
    change (IU4101ProductRows.zeroEncode (read M (read M v z) t.v)).v =
      (IU4101ProductRows.zeroEncode (read M (read M y z) q'.v)).v at rw'
    rw [dv.2.1 t,dy.2.1 q'] at rw'
    exact rw'.symm.trans (ut.symm.trans dq)
  have e := (render_edge_mem (P:=P) (p:=p) (x:=D) (base:=baseD) rank table ld ud sa _ _).mp hit
  unfold Edge at e
  rw [edge_index_extensional raw rank _ _ _ _ eqbot rfl,neD] at e
  exact nz e.symm


theorem symbols_readable_from_records {z i D U : M.obj}
    (move : ∀ r, Record z i D r → Record z i U r) :
    ∀ x, Symbol z i D x → Symbol z i U x := by
  intro x hx
  let w := IU311Internal.unary M x
  have st := IU311Internal.tab_spec (1 : N M).v (V.const x)
  have wp : WordOn (Symbol z i D) (1 : N M) w :=
    ⟨st.1,fun j h => (st.2 _ h).symm ▸ hx⟩
  have record : Record z i D (M.ordered (0 : N M).v (M.ordered w M.empty)) := by
    refine ⟨0,1,0,w,M.empty,wp,⟨?_,fun j h => (M.empty_spec _ h).elim⟩,?_,rfl⟩
    · intro a
      exact ⟨fun h => (M.empty_spec _ h).elim,fun ⟨j,h,_⟩ => (M.empty_spec _ h).elim⟩
    · intro j _ h
      exact (lt0 _ h).elim
  obtain ⟨m,n,k,a,b,wa,_,_,eq⟩ := move _ record
  have e := (op_inj (op_inj eq).2).1
  subst a
  have h : n = 1 := N.ext (domain_unique wa.1 wp.1)
  subst n
  have iz := zero_in_one M
  exact (st.2 _ iz) ▸ wa.2 _ iz

theorem render_reflects_second {P : RawPlan M}
    {Y z s p K D U baseD baseU : M.obj} (rank : N M) {table : Real M}
    (arm : IU4101DualSuccessorPlacement.LowerArm table)
    {loD upD loU upU : Fn M}
    (ld : Inside loD) (ud : Inside upD) (lu : Inside loU) (uu : Inside upU)
    (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (sa : M.mem s P.a) (zv : IU4102.void z) (one : IU4102.succ z s)
    (dx : M.mem D P.X) (ux : M.mem U P.X)
    (bd : M.mem baseD P.X) (bu : M.mem baseU P.X)
    (clD : LowerComplete p z D loD) (clU : LowerComplete p z U loU)
    (cuD : UpperComplete z s D upD) (cuU : UpperComplete z s U upU) :
    let y := render P.a z s p D baseD rank table loD upD
    let v := render P.a z s p U baseU rank table loU upU
    SameRoster z y v ∧ SameMaskFamily z s y v → SameRoster z D U ∧ SameMaskFamily z s D U := by
  let y := render P.a z s p D baseD rank table loD upD
  let v := render P.a z s p U baseU rank table loU upU
  change SameRoster z y v ∧ SameMaskFamily z s y v → _
  rintro ⟨sameBottom,sameMask⟩
  have dy := render_actual (x:=D) rank table ld ud raw za sa zv one bd
  have dv := render_actual (x:=U) rank table lu uu raw za sa zv one bu
  have move (x : M.obj) : PrintedRecord p z D x ↔ PrintedRecord p z U x := by
    rw [←clD,←clU]
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨k,e⟩ := (sameBottom _).mp ⟨j,rfl⟩
      have e' := congrArg (fun x => (IU4101ProductRows.zeroEncode x).v) e
      rw [dy.2.1 j,dv.2.1 k] at e'
      exact ⟨k,e'⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨j,e⟩ := (sameBottom _).mpr ⟨k,rfl⟩
      have e' := congrArg (fun x => (IU4101ProductRows.zeroEncode x).v) e
      rw [dy.2.1 j,dv.2.1 k] at e'
      exact ⟨j,e'⟩
  have b : SameRoster z D U :=
    (letters_iff_same_roster P hy za zv dx ux).mp
      ((same_range_iff_same_letters raw).mp
        (fun x => (output_range _ _ _ _).trans ((move x).trans (output_range _ _ _ _).symm)))
  have dToU (x : M.obj) (h : Record z s D x) : Record z s U x := by
    obtain ⟨j,rfl⟩ := (cuD _).mpr h
    obtain ⟨_,⟨k,rfl⟩,eq⟩ := sameMask.1 _ ⟨j,rfl⟩
    have r : packedRecord z s D (upD j) = packedRecord z s U (upU k) :=
      Classical.byContradiction (fun n => complete_renders_separate_upper rank arm ld ud lu uu raw hy
        za sa zv one dx ux bd bu clD clU cuD cuU b n eq)
    exact (cuU _).mp ⟨k,r⟩
  have uToD (x : M.obj) (h : Record z s U x) : Record z s D x := by
    obtain ⟨k,rfl⟩ := (cuU _).mpr h
    obtain ⟨_,⟨j,rfl⟩,eq⟩ := sameMask.2 _ ⟨k,rfl⟩
    have r : packedRecord z s U (upU k) = packedRecord z s D (upD j) :=
      Classical.byContradiction (fun n => complete_renders_separate_upper rank arm lu uu ld ud raw hy
        za sa zv one ux dx bu bd clU clD cuU cuD (fun x => (b x).symm) n eq)
    exact (cuD _).mp ⟨j,r⟩
  exact (symbol_alphabet_exact hy za zv dx ux).mp
    (fun x => ⟨symbols_readable_from_records dToU x,symbols_readable_from_records uToD x⟩)

/-- The genuine original second-cut relation is preserved and reflected
    by actual two-sort physical rendering under any complete
    re-enumerations, for the same table used in finite placement. -/
theorem rendered_second_prefix_iff {P : RawPlan M}
    {L C E Q W T A G K' M' B F' S Y q z s t p K D U baseD baseU : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K' M' P.X B F' S Y q P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (rank : N M) {table : Real M} (arm : IU4101DualSuccessorPlacement.LowerArm table)
    {loD upD loU upU : Fn M} (ld : Inside loD) (ud : Inside upD) (lu : Inside loU) (uu : Inside upU)
    (raw : IU311Internal.Raw M p K)
    (za : M.mem z P.a) (sa : M.mem s P.a) (zv : IU4102.void z)
    (one : IU4102.succ z s) (two : IU4102.succ s t)
    (dx : M.mem D P.X) (ux : M.mem U P.X) (bd : M.mem baseD P.X) (bu : M.mem baseU P.X)
    (clD : LowerComplete p z D loD) (clU : LowerComplete p z U loU)
    (cuD : UpperComplete z s D upD) (cuU : UpperComplete z s U upU) :
    IU4102.meet S t D U ↔
      IU4102.meet S t (render P.a z s p D baseD rank table loD upD)
        (render P.a z s p U baseU rank table loU upU) := by
  have ze := IU4103.emptyEq P.H zv M.empty_spec
  subst z
  obtain ⟨Y',ey⟩ := IU4101.rowSet tw.1 (.inl za)
  have ty (x : M.obj) := (ey x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  have dy := (render_actual (x:=D) rank table ld ud raw za sa zv one bd).1
  have dv := (render_actual (x:=U) rank table lu uu raw za sa zv one bu).1
  refine (exact_second_prefix diagram scheduled tw lad ha za sa zv one two dx ux).trans
    ((Iff.intro ?_ ?_).trans (exact_second_prefix diagram scheduled tw lad ha za sa zv one two dy dv).symm)
  · rintro ⟨a,b⟩
    exact render_preserves_second rank table ld ud lu uu raw ty za sa zv one dx ux bd bu clD clU cuD cuU a b
  · exact render_reflects_second rank arm ld ud lu uu raw ty za sa zv one dx ux bd bu clD clU cuD cuU

end IU4101TwoSortSeparation
