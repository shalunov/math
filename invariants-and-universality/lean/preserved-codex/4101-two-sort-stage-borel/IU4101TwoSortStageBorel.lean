import IU4101NumericBorel
import IU4101TwoSortStageNormal

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101TwoSortStageNormal IU4101RenderedObservation
open IU4101TwoSortRun IU4101TwoSortCoverage IU4101TwoSortFamily IU4101LookupPoolAlignment
open IU4101FirstSuccessorRecords IU4101BottomRecords IU4101CircuitExtension Classical
noncomputable section
namespace IU4101TwoSortStageBorel
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {R X : M.obj}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Comparisons (l q : N M) :=
  ∃ j k : N M, j < lo l ∧ k < lo l ∧ j ≠ k ∧ q = cp (look l j) (look l k)

theorem comparisons_code : NumRel (M:=M) Comparisons := by
  intro Γ A l q dl dq
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  exact (j.lt dl.up.up.lo).and ((k.lt dl.up.up.lo).and
    ((j.eq k).neg.and (dq.up.up.eq ((dl.up.up.look j).cp (dl.up.up.look k)))))

theorem distinct_borel {F : M.obj → N M → M.obj}
    (h : Presented R X (fun x q => F x (lo q) = F x (hi q))) :
    Presented R X (fun x l => Distinct (F x) l) := by
  refine (h.no_witness comparisons_code).congr (fun x hx l => ?_)
  constructor
  · intro no j k jh kh jk same
    exact no ⟨_,⟨j,k,jh,kh,jk,rfl⟩,by simpa using same⟩
  · rintro yes ⟨q,⟨j,k,jh,kh,jk,rfl⟩,same⟩
    exact yes j k jh kh jk (by simpa using same)

def Entries (l q : N M) := ∃ j : N M, j < lo l ∧ q = look l j

theorem entries_code : NumRel (M:=M) Entries := by
  intro Γ A l q dl dq
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  exact (j.lt dl.up.lo).and (dq.up.eq (dl.up.look j))

theorem all_entries {B : M.obj → N M → Prop} (h : Presented R X B) :
    Presented R X (fun x l => ∀ j : N M, j < lo l → B x (look l j)) := by
  refine (h.all_where entries_code).congr (fun x hx l => ?_)
  constructor
  · intro all j h
    exact all (look l j) ⟨j,h,rfl⟩
  · intro all q h
    obtain ⟨j,jh,eq⟩ := h
    rw [eq]
    exact all j jh

def MatchesFrom (v q : N M) := ∃ j : N M, j < lo (lo v) ∧ q = cp (look (lo v) j) (hi v)

theorem matches_from_code : NumRel (M:=M) MatchesFrom := by
  intro Γ A v q dv dq
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  exact (j.lt dv.up.lo.lo).and (dq.up.eq ((dv.up.lo.look j).cp dv.up.hi))

theorem occurs_borel {F : M.obj → N M → M.obj}
    (h : Presented R X (fun x q => F x (lo q) = F x (hi q))) :
    Presented R X (fun x v => Occurs (F x) (lo v) (hi v)) := by
  refine (h.exists_where matches_from_code).congr (fun x hx v => ?_)
  constructor
  · rintro ⟨q,entry,same⟩
    obtain ⟨j,jh,eq⟩ := entry
    refine ⟨j,jh,?_⟩
    simpa [eq] using same
  · rintro ⟨j,jh,same⟩
    exact ⟨cp (look (lo v) j) (hi v),⟨j,jh,rfl⟩,by simpa using same⟩

theorem bottom_equality (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (zv : IU4102.void e.z) :
    Presented e.B e.P.X (fun x j => outputAt (Aligned e.p) e.z x (lo j) =
      outputAt (Aligned e.p) e.z x (hi j)) := by
  obtain ⟨L,ml,wf,go⟩ := IU4101RawNameCircuit.actual_bottom_payload_equality_circuit
    e.P basis za zv (aligned_raw raw).1
  refine ⟨M.empty,L,fun j => cp (lo j) (hi j),fun dj => dj.lo.cp dj.hi,
    IU4101RawNameCircuit.empty_matrix M,ml,wf,fun x hx => ?_⟩
  obtain ⟨t,ev,r⟩ := go x hx
  exact ⟨t,ev,fun j => r (lo j) (hi j)⟩

theorem upper_equality_and_valid (e : Params M) {C : M.obj} (basis : Refined e.P C e.B)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z)
    (one : IU4102.succ e.z e.s) :
    (Presented e.B e.P.X (fun x j => packedRecord e.z e.s x (lo j) =
      packedRecord e.z e.s x (hi j))) ∧ (Presented e.B e.P.X (fun x j => Valid e.z e.s x j)) := by
  obtain ⟨E,L,me,ml,well,go⟩ := IU4101PackedEquality.actual_packed_record_circuit e.P basis za zv sa one
  refine ⟨⟨E,L,fun j => IU4101PackedEquality.eqRecord (lo j) (hi j),
    fun dj => (Num.const _).cp (dj.lo.cp dj.hi),me,ml,well,fun x hx => ?_⟩,
    ⟨E,L,IU4101PackedEquality.validRecord,fun dj => (Num.const _).cp dj,me,ml,well,fun x hx => ?_⟩⟩
  · obtain ⟨t,ev,r,_⟩ := go x hx
    exact ⟨t,ev,fun j => r _ _⟩
  · obtain ⟨t,ev,_,r⟩ := go x hx
    exact ⟨t,ev,r⟩

theorem candidate_row (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x j => IU4102.row e.B (hi j).v (image (withSource e x) (lo j))) := by
  obtain ⟨E,L,me,ml,well,go⟩ := IU4101RenderedRowCircuit.actual_rendered_row_circuit e basis raw za sa zv one
  refine ⟨E,L,fun j => IU4101RenderedRowCircuit.wordGate (lo j) (hi j),
    fun dj => (Num.const _).cp (dj.lo.cp dj.hi),me,ml,well,fun x hx => ?_⟩
  obtain ⟨t,ev,r⟩ := go x hx
  exact ⟨t,ev,fun j => r _ _⟩

theorem actual_legal (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x v => Legal (withSource e x) v) := by
  obtain ⟨up,valid⟩ := upper_equality_and_valid e basis za sa zv one
  have l := (distinct_borel (bottom_equality e basis raw za zv)).pull (f:=stageL) (fun d => d.lo)
  have u := (distinct_borel up).pull (f:=stageU) (fun d => d.hi.lo)
  have t := (all_entries valid).pull (f:=stageU) (fun d => d.hi.lo)
  have row := (candidate_row e basis raw za sa zv one).pull
    (f:=fun v => cp v (stageRow v)) (fun d => d.cp d.hi.hi.lo)
  exact ((l.and (u.and t)).and row).congr (fun x _ v => by
    simpa only [lo_cp,hi_cp,Clean,withSource] using (legal_iff (withSource e x) raw za sa zv one v).symm)

theorem actual_initial (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q => InitialSafe (withSource e x) (lo q) (hi q)) := by
  have h := (actual_legal e basis raw za sa zv one).pull (f:=hi) (fun d => d.hi)
  have p := Presented.static e.P basis
    (B:=fun q => Included e (stageRow (hi q)) (lo q))
    (fun d => included_code e d.hi.hi.hi.lo d.lo)
  exact h.and p

theorem actual_transition_at (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x j =>
      Transition (withSource e x) (fun _ => hi (hi (hi j))) (lo j) (lo (hi j)) (lo (hi (hi j)))) := by
  let state (j : N M) := lo (hi (hi j))
  have h := (actual_legal e basis raw za sa zv one).pull (f:=state) (fun d => d.hi.hi.lo)
  have f := Presented.static e.P basis
    (B:=fun j => FixedStep e (lo j) (lo (hi j)) (state j))
    (fun d => fixed_step_code e d.lo d.hi.lo d.hi.hi.lo)
  obtain ⟨up,_⟩ := upper_equality_and_valid e basis za sa zv one
  have l := (occurs_borel (bottom_equality e basis raw za zv)).pull
    (f:=fun j => cp (stageL (state j)) (lo j)) (fun d => d.hi.hi.lo.lo.cp d.lo)
  have u := (occurs_borel up).pull
    (f:=fun j => cp (stageU (state j)) (hi (hi (hi j)))) (fun d => d.hi.hi.lo.hi.lo.cp d.hi.hi.hi)
  refine (h.and (f.and (l.and u))).congr (fun x hx j => ?_)
  simpa only [lo_cp,hi_cp,FixedStep,Uniform,IncludedOpen,withSource,state] using
    (transition_iff (withSource e x) (fun _ => hi (hi (hi j))) (lo j) (lo (hi j)) (state j)).symm

end IU4101TwoSortStageBorel
