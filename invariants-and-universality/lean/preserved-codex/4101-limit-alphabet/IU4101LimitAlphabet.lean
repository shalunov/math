import IU4101LimitActualDigits

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitActualDigits IU4101LimitMarkerDigits IU4101ParentWordLift IU4101OrdinalWords
open IU4101RawPayload IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101LimitAlphabet
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 60000000
set_option maxRecDepth 15000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def valid (P : RawPlan M) (r q : N M) :=
  lo q = 0 ∨ lo q = 1 ∨ active P (lo (hi q)) ∧ M.mem (rank P.I (lo (hi q))) (rank P.I r)

theorem valid_code (P : RawPlan M) {r q : Γ → N M} (dr : Num A r) (dq : Num A q) :
    IU823FO.D A (fun x => valid P (r x) (q x)) :=
  (dq.lo.eq (Num.const 0)).or ((dq.lo.eq (Num.const 1)).or
    ((active_code P dq.hi.lo).and ((rank_code (V.const P.I) dq.hi.lo).mem (rank_code (V.const P.I) dr))))

def letter (P : RawPlan M) (B C E D : M.obj) (r q : N M) :=
  if lo q = 0 then dummyAt P B C E D r
  else if lo q = 1 then symbolAt P B C E D r (cp (single r) (S (hi q)))
  else markAt P B C E D (lo (hi q)) r (hi (hi q))

theorem letter_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r q : Γ → N M}
    (dD : V A D) (dr : Num A r) (dq : Num A q) :
    V A (fun x => letter P B C E (D x) (r x) (q x)) :=
  V.ite (dq.lo.eq (Num.const 0)) (symbol_at_code P B C E dD dr ((single_code dr).cp (Num.const 0)))
    (V.ite (dq.lo.eq (Num.const 1)) (symbol_at_code P B C E dD dr ((single_code dr).cp dq.hi.s))
      (mark_at_code P B C E dD dq.hi.lo dr dq.hi.hi))

def tag (q : N M) :=
  if lo q = 0 then cp 0 0
  else if lo q = 1 then cp 1 0
  else cp (S 1) (lo (hi q))

theorem tag_code {q : Γ → N M} (dq : Num A q) : Num A (fun x => tag (q x)) :=
  Num.cond (dq.lo.eq (Num.const 0)) (Num.const (cp 0 0))
    (Num.cond (dq.lo.eq (Num.const 1)) (Num.const (cp 1 0)) ((Num.const (S 1)).cp dq.hi.lo))

def digitAt (P : RawPlan M) (L W B C E D : M.obj) (r q n : N M) :=
  if lo q = 0 then dummyAt P B C E D (rungIndex P L r n)
  else if lo q = 1 then actualDigit P L W B C E D r (hi q) n
  else digit P L B C E D (lo (hi q)) r (hi (hi q)) n

theorem digit_at_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r q n : Γ → N M} (dD : V A D) (dr : Num A r) (dq : Num A q) (dn : Num A n) :
    V A (fun x => digitAt P L W B C E (D x) (r x) (q x) (n x)) :=
  let s := rung_index_code P L dr dn
  V.ite (dq.lo.eq (Num.const 0)) (symbol_at_code P B C E dD s ((single_code s).cp (Num.const 0)))
    (V.ite (dq.lo.eq (Num.const 1)) (actual_digit_code P L W B C E dD dr dq.hi dn)
      (digit_code P L B C E dD dq.hi.lo dr dq.hi.hi dn))

theorem dummy_exact {P : RawPlan M} {B C E D : M.obj} {r : N M} (ar : active P r) :
    dummyAt P B C E D r = DummyRoot r := by
  unfold dummyAt DummyRoot
  rw [from_valid (single_legal ar)]
  simp [leafValue]

/-- Complete tagged numeral roster for all original letters at the
    given true nonzero limit. Earlier ownership is guarded by the
    original ordinal membership, not by numerical index order. -/
theorem all_letters {P : RawPlan M} {B C E D x : M.obj} {r : N M} (ar : active P r)
    (lr : IU4102.lim (rank P.I r)) :
    M.mem x (Alphabet P B C E D r) ↔ ∃ q : N M, valid P r q ∧ x = letter P B C E D r q := by
  rw [alphabet_cases ar]
  constructor
  · rintro (rfl|⟨k,rfl⟩|⟨s,_,sa,sr,a,_,rfl⟩)
    · exact ⟨cp 0 0,.inl (lo_cp _ _),by simp [letter,lo_cp,dummy_exact ar]⟩
    · exact ⟨cp 1 k,.inr (.inl (lo_cp _ _)),by simp [letter,lo_cp,hi_cp,nz,actual_is_root ar]⟩
    · exact ⟨cp (S 1) (cp s a),.inr (.inr (by simpa only [hi_cp,lo_cp] using And.intro sa (step_below sr))),
        by simp [letter,lo_cp,hi_cp,sn,(ne_of_lt (next (1 : N M))).symm]⟩
  · rintro ⟨q,h,rfl⟩
    by_cases d : lo q = 0
    · exact .inl (by simp [letter,d,dummy_exact ar])
    · by_cases a : lo q = 1
      · exact .inr (.inl ⟨hi q,by simp [letter,a,nz,actual_is_root ar]⟩)
      · obtain ⟨g,b⟩ := (h.resolve_left d).resolve_left a
        exact .inr (.inr ⟨_,_,g,.inr ⟨lr,b⟩,hi (hi q),rfl,by simp [letter,d,a]⟩)

theorem tag_marker_ne {q : N M} (h0 : lo q ≠ 0) (h1 : lo q ≠ 1) :
    lo (tag q) = S 1 := by simp [tag,h0,h1,lo_cp]

theorem tag_dummy {q : N M} (h : lo q = 0) : tag q = cp 0 0 := by simp [tag,h]

theorem tag_real {q : N M} (_h0 : lo q ≠ 0) (h1 : lo q = 1) : tag q = cp 1 0 := by simp [tag,h1,nz]

theorem root_tags_distinct {P : RawPlan M} {B C E D : M.obj} (r a : N M) :
    DummyRoot r ≠ ActualRoot P B C E D r a := by
  intro e
  have k := (op_inj (op_inj e).2).1
  exact nz ((N.ext k).symm)

theorem marker_tag_eq {q q' : N M} (a0 : lo q ≠ 0) (a1 : lo q ≠ 1) (b0 : lo q' ≠ 0) (b1 : lo q' ≠ 1) :
    tag q = tag q' ↔ lo (hi q) = lo (hi q') := by
  constructor
  · intro e
    have h := congrArg hi e
    simpa [tag,a0,a1,b0,b1,hi_cp] using h
  · intro e
    simp [tag,a0,a1,b0,b1,e]

theorem dummy_marker_tag_neq {q q' : N M} (a0 : lo q = 0) (b0 : lo q' ≠ 0) (b1 : lo q' ≠ 1) :
    tag q ≠ tag q' := by
  intro e
  have h := congrArg lo e
  rw [tag_dummy a0,lo_cp,tag_marker_ne b0 b1] at h
  exact sn _ h.symm

theorem real_marker_tag_neq {q q' : N M} (a0 : lo q ≠ 0) (a1 : lo q = 1)
    (b0 : lo q' ≠ 0) (b1 : lo q' ≠ 1) : tag q ≠ tag q' := by
  intro e
  have h := congrArg lo e
  rw [tag_real a0 a1,lo_cp,tag_marker_ne b0 b1] at h
  exact ne_of_lt (next (1 : N M)) h

theorem letter_marker_ne {P : RawPlan M} {B C E D : M.obj} {r q q' : N M}
    (ra : active P r) (lr : IU4102.lim (rank P.I r)) (b : valid P r q') (b0 : lo q' ≠ 0)
    (b1 : lo q' ≠ 1) (root : lo q = 0 ∨ lo q = 1) :
    letter P B C E D r q ≠ letter P B C E D r q' := by
  obtain ⟨s,ss⟩ := (b.resolve_left b0).resolve_left b1
  intro em
  have hr := marker_not_single (B:=B) (C:=C) (E:=E) (D:=D) s ra (.inr ⟨lr,ss⟩) (hi (hi q'))
  rcases root with d | a
  · apply hr (M.ordered (0 : N M).v M.empty)
    simpa [letter,d,b0,b1,dummy_exact ra,DummyRoot] using em.symm
  · apply hr (M.ordered (1 : N M).v (IU4101LimitRungClasses.classAt C E (rank P.I r)
      (IU4101LimitRungClasses.evaluated B (rank P.I r) D (hi q))))
    simpa [letter,a,nz,b0,b1,actual_is_root ra,ActualRoot] using em.symm

/-- The three printed tag cases and all true original rung coordinates
    completely (and only) determine the original limit-alphabet letter. -/
theorem letter_code_reflects {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) {D : M.obj} (dx : M.mem D P.X)
    {r q q' : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r)) (v : valid P r q) (v' : valid P r q') :
    (tag q = tag q' ∧ ∀ n, digitAt P L W B C E D r q n = digitAt P L W B C E D r q' n) ↔
      letter P B C E D r q = letter P B C E D r q' := by
  have rootDummy (q : N M) (h : lo q = 0) : letter P B C E D r q = DummyRoot r := by
    simp [letter,h,dummy_exact ra]
  have rootReal (q : N M) (_h0 : lo q ≠ 0) (h : lo q = 1) :
      letter P B C E D r q = ActualRoot P B C E D r (hi q) := by
    simp [letter,h,nz,actual_is_root ra]
  have dd (q q' : N M) (a : lo q = 0) (b : lo q' = 1) : tag q ≠ tag q' := by
    have no : lo q' ≠ 0 := fun h => nz (b.symm.trans h)
    intro eq
    have eq' := congrArg lo eq
    rw [tag_dummy a,tag_real no b,lo_cp,lo_cp] at eq'
    exact nz eq'.symm
  by_cases dq : lo q = 0
  · by_cases dq' : lo q' = 0
    · simp [tag,digitAt,letter,dq,dq']
    · by_cases rq' : lo q' = 1
      · exact ⟨fun h => (dd q q' dq rq' h.1).elim,fun h =>
          (root_tags_distinct r (hi q') ((rootDummy _ dq).symm.trans (h.trans (rootReal _ dq' rq')))).elim⟩
      · exact ⟨fun h => (dummy_marker_tag_neq dq dq' rq' h.1).elim,
          fun h => (letter_marker_ne ra lr v' dq' rq' (.inl dq) h).elim⟩
  · by_cases rq : lo q = 1
    · by_cases dq' : lo q' = 0
      · exact ⟨fun h => (dd q' q dq' rq h.1.symm).elim,fun h =>
          (root_tags_distinct r (hi q) ((rootDummy _ dq').symm.trans (h.symm.trans (rootReal _ dq rq)))).elim⟩
      · by_cases rq' : lo q' = 1
        · simp [tag,digitAt,letter,rq,rq',nz,actual_is_root ra]
          exact actual_stream_reflects ha lad diagram tw dx ra lr _ _
        · exact ⟨fun h => (real_marker_tag_neq dq rq dq' rq' h.1).elim,
            fun h => (letter_marker_ne ra lr v' dq' rq' (.inr rq) h).elim⟩
    · by_cases dq' : lo q' = 0
      · exact ⟨fun h => (dummy_marker_tag_neq dq' dq rq h.1.symm).elim,
          fun h => (letter_marker_ne ra lr v dq rq (.inl dq') h.symm).elim⟩
      · by_cases rq' : lo q' = 1
        · exact ⟨fun h => (real_marker_tag_neq dq' rq' dq rq h.1.symm).elim,
            fun h => (letter_marker_ne ra lr v dq rq (.inr rq') h.symm).elim⟩
        · obtain ⟨a,ab⟩ := (v.resolve_left dq).resolve_left rq
          obtain ⟨b,bb⟩ := (v'.resolve_left dq').resolve_left rq'
          rw [marker_tag_eq dq rq dq' rq']
          simp only [digitAt,letter,dq,rq,dq',rq',↓reduceIte]
          constructor
          · rintro ⟨same,all⟩
            have al (j : N M) := all j
            simp only [same] at al
            have h := (marker_coordinate_reflects ha lad diagram b ra lr bb _ _).mp al
            rw [same]
            exact mark_preserves b ra (.inr ⟨lr,bb⟩) h
          · intro em
            obtain ⟨same,h⟩ := mark_owner a b ra (.inr ⟨lr,ab⟩) (.inr ⟨lr,bb⟩) _ _ em
            refine ⟨same,?_⟩
            rw [same] at h
            intro j
            rw [same]
            exact (marker_coordinate_reflects ha lad diagram b ra lr bb _ _).mpr h j


def stream (P : RawPlan M) (L W B C E D : M.obj) (r q : N M) :=
  IU311Internal.tab M M.omega (fun i => digitAt P L W B C E D r q (asN M i))

theorem stream_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} {r q : Γ → N M}
    (dD : V A D) (dr : Num A r) (dq : Num A q) :
    V A (fun x => stream P L W B C E (D x) (r x) (q x)) :=
  IU311Internal.vTab (V.const M.omega)
    (digit_at_code P L W B C E dD.up dr.up dq.up (Num.norm (V.last A)))

theorem stream_read (P : RawPlan M) (L W B C E D : M.obj) (r q : N M) :
    IU311Internal.On M M.omega (stream P L W B C E D r q) ∧
      ∀ j : N M, read M (stream P L W B C E D r q) j.v = digitAt P L W B C E D r q j := by
  obtain ⟨g,rd⟩ := IU311Internal.tab_spec M.omega (digit_at_code P L W B C E
    (V.const D) (Num.const r) (Num.const q) (Num.norm (V.root M)))
  exact ⟨g,fun j => by simpa only [stream,asN_v] using rd j.v j.ok⟩

def fullCode (P : RawPlan M) (L W B C E D : M.obj) (r q : N M) :=
  M.ordered (tag q).v (stream P L W B C E D r q)

theorem full_code_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} {r q : Γ → N M}
    (dD : V A D) (dr : Num A r) (dq : Num A q) :
    V A (fun x => fullCode P L W B C E (D x) (r x) (q x)) :=
  (tag_code dq).v.ord (stream_code P L W B C E dD dr dq)

theorem full_code_exact {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) {D : M.obj} (dx : M.mem D P.X)
    {r q q' : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r)) (v : valid P r q) (v' : valid P r q') :
    fullCode P L W B C E D r q = fullCode P L W B C E D r q' ↔
      letter P B C E D r q = letter P B C E D r q' := by
  have a := stream_read P L W B C E D r q
  have b := stream_read P L W B C E D r q'
  refine Iff.trans ?_ (letter_code_reflects ha lad diagram tw dx ra lr v v')
  constructor
  · intro e
    obtain ⟨tag,stream⟩ := op_inj e
    refine ⟨N.ext tag,fun j => ?_⟩
    rw [←a.2 j,←b.2 j,stream]
  · rintro ⟨et,ds⟩
    apply IU4101ParentedValueBank.ordered_eq.mpr
    refine ⟨congrArg N.v et,IU311Internal.On.ext a.1 b.1 ?_⟩
    intro i iw
    let n : N M := ⟨i,iw⟩
    exact (a.2 n).trans ((ds n).trans (b.2 n).symm)

def readName (P : RawPlan M) (B C E D : M.obj) (r : N M) (x : M.obj) :=
  pick 0 (TraceP.Least (fun q => valid P r q ∧ x = letter P B C E D r q))

theorem read_name_code (P : RawPlan M) (B C E : M.obj) {D x : Γ → M.obj} {r : Γ → N M}
    (dD : V A D) (dr : Num A r) (dx : V A x) :
    Num A (fun s => readName P B C E (D s) (r s) (x s)) := by
  unfold readName TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and ((valid_code P dr.up i).and (dx.up.eq (letter_code P B C E dD.up dr.up i)))
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp
    ((valid_code P dr.up.up j).and (dx.up.up.eq (letter_code P B C E dD.up.up dr.up.up j))).neg

theorem read_name_spec {P : RawPlan M} {B C E D x : M.obj} {r : N M} (ra : active P r)
    (lr : IU4102.lim (rank P.I r)) (hx : M.mem x (Alphabet P B C E D r)) :
    TraceP.Least (fun q => valid P r q ∧ x = letter P B C E D r q) (readName P B C E D r x) := by
  let t := Num.norm (V.root M)
  obtain ⟨j,hj⟩ := TraceP.least_exists
    ((valid_code P (Num.const r) t).and ((V.const x).eq (letter_code P B C E (V.const D) (Num.const r) t)))
    ((all_letters ra lr).mp hx)
  have e : readName P B C E D r x = j :=
    pick_spec hj (fun _ h => anti (TraceP.Least.le h hj.1) (TraceP.Least.le hj h.1))
  exact e.symm ▸ hj

/-- An actual internal graph of the one tagged coordinate encoding on
    the whole original limit alphabet. The code is independent of the
    raw numerical alias of the same genuine alphabet element. -/
theorem actual_limit_alphabet_code {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) {D : M.obj} (dx : M.mem D P.X)
    {r : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r)) :
    ∃ F, IU4102.fam F (IU4102.el (Alphabet P B C E D r)) ∧ IU4101.inj F ∧
      (∀ q : N M, valid P r q → IU4102.val F (letter P B C E D r q) (fullCode P L W B C E D r q)) := by
  let k := read_name_code P B C E (V.const D) (Num.const r) (V.root M)
  obtain ⟨F,gF,eF⟩ := graph_exact (Alphabet P B C E D r) (P:=fun _ => True)
    (full_code_code P L W B C E (V.const D) (Num.const r) k) (fun _ _ => trivial)
  refine ⟨F,gF,?_,?_⟩
  · intro x y f ex ey
    obtain ⟨hx,ex⟩ := (eF x f).mp ex
    obtain ⟨hy,ey⟩ := (eF y f).mp ey
    obtain ⟨vx,xq⟩ := (read_name_spec ra lr hx).1
    obtain ⟨vy,yq⟩ := (read_name_spec ra lr hy).1
    exact xq.trans (((full_code_exact ha lad diagram tw dx ra lr vx vy).mp
      (ex.symm.trans ey)).trans yq.symm)
  · intro q v
    have hx : M.mem (letter P B C E D r q) (Alphabet P B C E D r) := (all_letters ra lr).mpr ⟨q,v,rfl⟩
    obtain ⟨vy,yq⟩ := (read_name_spec ra lr hx).1
    exact (eF _ _).mpr ⟨hx,(full_code_exact ha lad diagram tw dx ra lr v vy).mpr yq⟩


theorem digit_typed {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {r q : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r)) (v : valid P r q) (j : N M) :
    M.mem (digitAt P L W B C E D r q j) (Alphabet P B C E D (rungIndex P L r j)) := by
  by_cases h0 : lo q = 0
  · exact (alphabet_members P B C E D _ _).mpr
      ⟨cp (single (rungIndex P L r j)) 0,by simp [digitAt,h0,dummyAt]⟩
  · by_cases h1 : lo q = 1
    · exact (alphabet_members P B C E D _ _).mpr
        ⟨cp (single (rungIndex P L r j)) (IU823FO.S (slotAt P L W D r (hi q) j)),by simp [digitAt,h1,nz,actualDigit]⟩
    · obtain ⟨au,ur⟩ := (v.resolve_left h0).resolve_left h1
      obtain ⟨F,_,rd⟩ := actual_marker_stream ha lad diagram (D:=D) au ra lr ur (hi (hi q))
      have tj := (rd j).2.1
      rw [(rd j).1] at tj
      simpa [digitAt,h0,h1] using tj

end IU4101LimitAlphabet
