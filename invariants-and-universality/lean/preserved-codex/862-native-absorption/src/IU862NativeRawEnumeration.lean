import IU862NativeGoodPrefixes
import IU881Choice

/-! Exact raw representatives for one degree tuple at a time.
No degree-wide choice of representatives is defined. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800

def RepresentsRows (M : Model.{u}) (I p r : M.obj) :=
  Maps M I (C M) r ∧ ∀ i, M.mem i I → degree (view M (read M r i)) = read M p i

/-- Internal AD chooses representatives of this one countable tuple.
A finite tuple is padded off the actual supplied initial domain. -/
theorem representative_bank_of_ad (ad : AD M) {I p : M.obj}
    (hi : M.sub I M.omega) (hp : Maps M I (Deg M) p) :
    ∃ r, RepresentsRows M I p r := by
  let X := fun i => if M.mem i I then read M p i else degree (blank M)
  have dx : V (base M) X := V.ite ((V.root M).mem (V.const I))
    ((V.const p).rd (V.root M)) (V.const _)
  obtain ⟨G,hG⟩ := IU881.choose_degrees ad (InternalGraph M M.omega X) (by
    intro i
    rw [at_read (internal_graph_spec dx) i.ok]
    unfold X
    split
    · obtain ⟨a,e⟩ := (deg_spec _).mp (hp.2 _ ‹_›)
      rw [e]
      exact IU881.in_degrees _
    · exact IU881.in_degrees _)
  let f := fun i => (view M (read M G i)).v
  have d : V (base M) f := (RV.view ((V.const G).rd (V.root M))).v
  have gr : GraphOn M I (InternalGraph M I f) f := internal_graph_spec d
  refine ⟨_,maps_of_graph gr (fun i _ => (C_spec _).mpr ⟨view M (read M G i),rfl⟩),?_⟩
  intro i h
  let n : N M := ⟨i,hi _ h⟩
  have e := hG n
  rw [at_read (internal_graph_spec dx) n.ok] at e
  change degree (view M (read M G i)) = X i at e
  change degree (view M (read M (InternalGraph M I f) i)) = read M p i
  rw [at_read gr h]
  unfold f
  rw [view_eq,e]
  exact ite_eq_left h

def Candidate (M : Model.{u}) (R : M.obj) (i j : N M) :=
  pick (read M R i.v) (fun y => ∃ s : Real M, y = s.v ∧
    Gives (view M (read M R i.v)) s j ∧
    degree s = degree (view M (read M R i.v)))

variable {Γ : Type u} {A : Ctx M Γ}

theorem vCandidate (R : M.obj) {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    V A (fun t => Candidate M R (i t) (j t)) := by
  apply V.pick (r:=fun t y => ∃ s : Real M, y = s.v ∧
    Gives (view M (read M R (i t).v)) s (j t) ∧
    degree s = degree (view M (read M R (i t).v))) ((V.const R).rd di.v)
  apply D.exR
  let s := RV.view (V.last A.up)
  let r := RV.view ((V.const R).rd di.up.up.v)
  exact ((V.last A).up.eq s.v).and ((dGives r s dj.up.up).and ((V.degree s).eq (V.degree r)))

theorem candidate_in_class {I p R : M.obj} (r : RepresentsRows M I p R)
    {i j : N M} (hi : M.mem i.v I) :
    M.mem (Candidate M R i j) (C M) ∧
      degree (view M (Candidate M R i j)) = read M p i.v := by
  let P := fun y => ∃ s : Real M, y = s.v ∧
    Gives (view M (read M R i.v)) s j ∧ degree s = degree (view M (read M R i.v))
  have e := (pick_iff (read M R i.v) P (Candidate M R i j)).mp rfl
  rcases e with ⟨⟨s,t,_,q⟩,_⟩|⟨t,_⟩
  · rw [t,view_eq]
    exact ⟨(C_spec _).mpr ⟨s,rfl⟩,q.trans (r.2 _ hi)⟩
  · rw [t]
    exact ⟨r.1.2 _ hi,r.2 _ hi⟩

theorem candidate_covers {I p R : M.obj} (r : RepresentsRows M I p R)
    {i : N M} (hi : M.mem i.v I) {s : Real M} (h : degree s = read M p i.v) :
    ∃ j : N M, Candidate M R i j = s.v := by
  have e := (degree_eq _ _).mp (h.trans (r.2 _ hi).symm)
  obtain ⟨j,d⟩ := codes_cover e.1
  refine ⟨j,pick_spec ⟨s,rfl,d,h.trans (r.2 _ hi).symm⟩ ?_⟩
  rintro y ⟨t,rfl,k,_⟩
  rw [gives_unique k d]

def DecodePrefix (M : Model.{u}) (R : M.obj) (n w : N M) :=
  InternalGraph M n.v (fun i => Candidate M R (asN M i) (look w (asN M i)))

theorem decode_graph (R : M.obj) (n w : N M) :
    GraphOn M n.v (DecodePrefix M R n w) (fun i => Candidate M R (asN M i) (look w (asN M i))) :=
  internal_graph_spec (vCandidate R (Num.norm (V.root M)) ((Num.const _).look (Num.norm (V.root M))))

theorem decode_read (R : M.obj) {n w i : N M} (hi : i < n) :
    read M (DecodePrefix M R n w) i.v = Candidate M R i (look w i) := by
  rw [at_read (decode_graph R n w) hi,asN_v]

theorem vDecodePrefix (R : M.obj) {n w : Γ → N M} (dn : Num A n) (dw : Num A w) :
    V A (fun t => DecodePrefix M R (n t) (w t)) := by
  apply V.spec (r:=fun t g => GraphOn M (n t).v g
    (fun i => Candidate M R (asN M i) (look (w t) (asN M i))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let i := Num.norm (V.last A.up.up)
    exact (((V.last _).mem dn.up.up.up.v).and
      ((V.last A.up).up.eq ((V.last _).ord (vCandidate R i (dw.up.up.up.look i)))))
  · exact fun t g => ⟨fun h => M.ext _ _ fun z => (h z).trans (decode_graph R _ _ z).symm,
      by rintro rfl; exact decode_graph R _ _⟩

theorem decode_has_representatives {I p R : M.obj} (r : RepresentsRows M I p R)
    {n w : N M} (sub : M.sub n.v I) :
    RepresentsRows M n.v (Restrict M n.v p) (DecodePrefix M R n w) := by
  constructor
  · refine maps_of_graph (decode_graph R n w) ?_
    intro i hi
    let j : N M := ⟨i,nat_sub_omega n _ hi⟩
    change M.mem (Candidate M R (asN M j.v) (look w (asN M j.v))) (C M)
    rw [asN_v]
    exact (candidate_in_class r (j:=look w j) (sub _ hi)).1
  · intro i hi
    let j : N M := ⟨i,nat_sub_omega n _ hi⟩
    change degree (view M (read M (DecodePrefix M R n w) j.v)) = read M (Restrict M n.v p) j.v
    rw [decode_read R hi,at_read (restrict_graph n.v p) hi]
    exact (candidate_in_class r (j:=look w j) (sub _ hi)).2

theorem matching_row_code {I p R r : M.obj} (baseR : RepresentsRows M I p R)
    {n : N M} (sub : M.sub n.v I) (rep : RepresentsRows M n.v (Restrict M n.v p) r)
    {i : N M} (hi : i < n) :
    ∃ j, Candidate M R i j = read M r i.v := by
  obtain ⟨s,e⟩ := (C_spec _).mp (rep.1.2 _ hi)
  have t := rep.2 i.v hi
  rw [e,view_eq,at_read (restrict_graph n.v p) hi] at t
  obtain ⟨j,h⟩ := candidate_covers baseR (sub _ hi) t
  exact ⟨j,h.trans e.symm⟩

def leastRowVal (M : Model.{u}) (R r : M.obj) (i : N M) :=
  pred (ShiftedIndex (fun j x => Candidate M R (asN M x) j = read M r x) i.v)

theorem leastRowVal_inside (R r : M.obj) : Inside (leastRowVal M R r) := by
  apply graph_exists
  unfold leastRowVal
  apply Num.pred
  apply numShiftedIndex
  · intro Γ A i p vi vp
    exact (vCandidate R (Num.norm vp) vi).eq ((V.const r).rd vp)
  · exact (Num.norm (V.root M)).v

theorem leastRowVal_spec {I p R r : M.obj} (baseR : RepresentsRows M I p R)
    {n : N M} (sub : M.sub n.v I) (rep : RepresentsRows M n.v (Restrict M n.v p) r)
    {i : N M} (hi : i < n) :
    Candidate M R i (leastRowVal M R r i) = read M r i.v := by
  let P := fun j x => Candidate M R (asN M x) j = read M r x
  have d : EnumDef M P := fun i p =>
    (vCandidate R (Num.norm p) i).eq ((V.const r).rd p)
  have h : CodeRange P i.v := by
    obtain ⟨j,e⟩ := matching_row_code baseR sub rep hi
    exact ⟨j,by simpa only [P,asN_v] using e⟩
  obtain ⟨j,g,e⟩ := shifted_index_on_range d h
  unfold leastRowVal
  change Candidate M R i (pred (ShiftedIndex P i.v)) = read M r i.v
  rw [e,pred_s]
  simpa only [P,asN_v] using g.1

/-- Every raw finite representative tuple of this one fixed degree
prefix is read by a finite word of actual oracle-program codes. -/
theorem encode_raw_prefix {I p R r : M.obj} (baseR : RepresentsRows M I p R)
    {n : N M} (sub : M.sub n.v I) (rep : RepresentsRows M n.v (Restrict M n.v p) r) :
    ∃ w : N M, lo w = n ∧ DecodePrefix M R n w = r := by
  let w := tab n (leastRowVal M R r)
  refine ⟨w,lo_tab _ _,?_⟩
  apply M.ext
  intro z
  rw [decode_graph,rep.1.1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro h
  let j : N M := ⟨i,nat_sub_omega n _ h⟩
  change (z = M.ordered j.v (Candidate M R (asN M j.v) (look w (asN M j.v)))) ↔
    z = M.ordered j.v (read M r j.v)
  rw [asN_v,look_tab (leastRowVal_inside R r) h,leastRowVal_spec baseR sub rep h]

end IU862.Native.Iteration.Raw
end
