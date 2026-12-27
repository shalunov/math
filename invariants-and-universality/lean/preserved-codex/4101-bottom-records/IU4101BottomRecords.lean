import IU4101BottomWords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomWords Classical
noncomputable section
namespace IU4101BottomRecords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def nameAt (z D : M.obj) (k : N M) :=
  if k = 0 then dummy M
  else letter (IU4101ProductRows.zeroEncode (read M (read M D z) (pred k).v))

theorem letter_code {r : Γ → Real M} (dr : RV A r) :
    RV A (fun t => letter (r t)) := IU311Internal.prepend_rv (Num.const _) dr

theorem name_at_code {z D : Γ → M.obj} {k : Γ → N M}
    (dz : V A z) (dD : V A D) (dk : Num A k) :
    RV A (fun t => nameAt (z t) (D t) (k t)) := by
  have h := letter_code ((FnV.rd ((dD.rd dz).rd dk.pred.v)).tape)
  let code := RV.view (V.ite (dk.eq (Num.const 0)) (V.const (dummy M).v) h.v)
  have e : (fun t => nameAt (z t) (D t) (k t)) = (fun t => view M
      (if k t = 0 then (dummy M).v else
        (letter (tape (val M (read M (read M (D t) (z t)) (pred (k t)).v)))).v)) := by
    funext t
    unfold nameAt IU4101ProductRows.zeroEncode
    by_cases ek : k t = 0 <;> simp [ek,view_eq]
  rw [e]
  exact code

theorem name_read_dummy (z D : M.obj) : nameAt z D 0 = dummy M := by simp [nameAt]

theorem name_read_vertex (z D : M.obj) (k : N M) :
    nameAt z D (S k) =
      letter (IU4101ProductRows.zeroEncode (read M (read M D z) k.v)) := by
  simp [nameAt,sn]

def letters (z D x : M.obj) : Prop := ∃ i : N M, x = (nameAt z D i).v

theorem letters_code {z D x : Γ → M.obj} (dz : V A z) (dD : V A D) (dx : V A x) :
    IU823FO.D A (fun t => letters (z t) (D t) (x t)) := by
  apply IU823FO.D.exN
  exact dx.up.eq (name_at_code dz.up dD.up (Num.norm (V.last A))).v

def wordAt (z D : M.obj) (p : N M) :=
  IU311Internal.tab M (lo p).v (fun i => (nameAt z D (look p (asN M i))).v)

theorem word_at_code {z D : Γ → M.obj} {p : Γ → N M} (dz : V A z) (dD : V A D) (dp : Num A p) :
    V A (fun t => wordAt (z t) (D t) (p t)) :=
  IU311Internal.vTab dp.lo.v (name_at_code dz.up dD.up (dp.up.look (Num.norm (V.last A)))).v

theorem word_at_is_word (z D : M.obj) (p : N M) :
    Word (lo p) (wordAt z D p) ∧ ∀ i, M.mem i (lo p).v →
      read M (wordAt z D p) i = (nameAt z D (look p (asN M i))).v := by
  have s := IU311Internal.tab_spec (lo p).v
    (name_at_code (V.const z) (V.const D) ((Num.const p).look (Num.norm (V.root M)))).v
  refine ⟨⟨s.1,fun i hi => ?_⟩,s.2⟩
  unfold wordAt
  rw [s.2 _ hi]
  exact (IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩

def letterIndex (z D x : M.obj) := pick 0 (TraceP.Least (fun i => x = (nameAt z D i).v))

theorem letter_index_code {z D x : Γ → M.obj} (dz : V A z) (dD : V A D) (dx : V A x) :
    Num A (fun t => letterIndex (z t) (D t) (x t)) := by
  unfold letterIndex TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  apply IU823FO.D.and (dx.up.eq (name_at_code dz.up dD.up k).v)
  apply IU823FO.D.allN
  let l := Num.norm (V.last A.up)
  exact (l.lt k.up).imp (dx.up.up.eq (name_at_code dz.up.up dD.up.up l).v).neg

theorem letter_index_spec {z D x : M.obj} (h : letters z D x) :
    x = (nameAt z D (letterIndex z D x)).v := by
  obtain ⟨k,l⟩ := TraceP.least_exists
    ((V.const x).eq (name_at_code (V.const z) (V.const D) (Num.norm (V.root M))).v) h
  have e : letterIndex z D x = k :=
    pick_spec l fun _ a => anti (TraceP.Least.le a l.1) (TraceP.Least.le l a.1)
  rw [e]
  exact l.1

/-- Every actual finite word in the bottom alphabet, including
    repetitions and nonstandard internally finite lengths, obtains
    an authentic single numeric code using least occurrences. -/
theorem all_word_codes {z D w : M.obj} {n : N M} (hw : Word n w)
    (on : ∀ i, M.mem i n.v → letters z D (read M w i)) :
    ∃ p : N M, lo p = n ∧ wordAt z D p = w := by
  let f (i : N M) := letterIndex z D (read M w i.v)
  have h : Inside f := graph_exists
    (letter_index_code (V.const z) (V.const D) ((V.const w).rd (Num.norm (V.root M)).v))
  let p := tab n f
  have length : lo p = n := lo_tab _ _
  refine ⟨p,length,?_⟩
  apply IU311Internal.On.ext (length ▸ (word_at_is_word z D p).1.1) hw.1
  intro x hx
  let i : N M := ⟨x,IU311Internal.bounded_nat n x hx⟩
  have reg : M.mem x (lo p).v := length.symm ▸ hx
  rw [(word_at_is_word z D p).2 _ reg,show asN M x = i from asN_v i]
  change (nameAt z D (look (tab n f) i)).v = read M w x
  rw [look_tab h hx]
  exact (letter_index_spec (on _ hx)).symm

def outputAt (P z D : M.obj) (i : N M) :=
  payload P (lo i) (lo (hi i)) (wordAt z D (hi i))

theorem output_at_code {P z D : Γ → M.obj} {i : Γ → N M}
    (dP : V A P) (dz : V A z) (dD : V A D) (di : Num A i) :
    V A (fun t => outputAt (P t) (z t) (D t) (i t)) :=
  payload_code dP di.lo di.hi.lo (word_at_code dz dD di.hi)

def outputStream (P z D : M.obj) :=
  IU311Internal.tab M M.omega (fun i => outputAt P z D (asN M i))

theorem stream_code {P z D : Γ → M.obj} (dP : V A P) (dz : V A z) (dD : V A D) :
    V A (fun t => outputStream (P t) (z t) (D t)) :=
  IU311Internal.vTab (V.const M.omega) (output_at_code dP.up dz.up dD.up (Num.norm (V.last A)))

theorem output_stream_spec (P z D : M.obj) :
    IU311Internal.On M M.omega (outputStream P z D) ∧
      ∀ i : N M, read M (outputStream P z D) i.v = outputAt P z D i := by
  have h := IU311Internal.tab_spec M.omega
    (output_at_code (V.const P) (V.const z) (V.const D) (Num.norm (V.root M)))
  exact ⟨h.1,fun i => by have rd := h.2 _ i.ok; rwa [asN_v] at rd⟩

def PrintedRecord (P z D x : M.obj) :=
  ∃ m n : N M, ∃ w, Word n w ∧ (∀ i, M.mem i n.v → letters z D (read M w i)) ∧
    x = payload P m n w

/-- The actual sequence enumerates exactly the printed bottom records,
    not a countable family specified by the wanted conclusion. -/
theorem output_range (P z D x : M.obj) :
    (∃ i : N M, x = read M (outputStream P z D) i.v) ↔ PrintedRecord P z D x := by
  constructor
  · rintro ⟨i,e⟩
    rw [(output_stream_spec P z D).2] at e
    have h := word_at_is_word z D (hi i)
    exact ⟨lo i,lo (hi i),wordAt z D (hi i),h.1,
      fun j hj => ⟨_,h.2 _ hj⟩,e⟩
  · rintro ⟨m,n,w,h,all,rfl⟩
    obtain ⟨p,np,wp⟩ := all_word_codes h all
    refine ⟨cp m p,?_⟩
    rw [(output_stream_spec P z D).2,outputAt,lo_cp,hi_cp,np,wp]

def outputRange (P z D x : M.obj) := ∃ i : N M, x = read M (outputStream P z D) i.v

theorem single_letter_word {z D x : M.obj} (h : letters z D x) :
    Word (1 : N M) (IU311Internal.unary M x) ∧
      ∀ i, M.mem i (1 : N M).v → read M (IU311Internal.unary M x) i = x := by
  have e := IU311Internal.tab_spec (1 : N M).v (V.const x)
  refine ⟨⟨e.1,fun i hi => ?_⟩, e.2⟩
  obtain ⟨j,rfl⟩ := h
  change M.mem (read M (IU311Internal.tab M (1 : N M).v (fun _ => (nameAt z D j).v)) i) _
  rw [e.2 _ hi]
  exact (IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩

theorem zero_in_one (M : Model.{u}) : M.mem (0 : N M).v (1 : N M).v :=
  IU633FO.succMem.mpr (.inr rfl)

theorem same_range_iff_same_letters {P K z D D' : M.obj} (raw : IU311Internal.Raw M P K) :
    (∀ x, outputRange P z D x ↔ outputRange P z D' x) ↔
      ∀ x, letters z D x ↔ letters z D' x := by
  constructor
  · intro R
    have helper {D₁ D₂ : M.obj}
        (move : ∀ v, outputRange P z D₁ v → outputRange P z D₂ v) (x : M.obj)
        (xL : letters z D₁ x) : letters z D₂ x := by
      obtain ⟨w,u⟩ := single_letter_word xL
      let out := payload P 0 1 (IU311Internal.unary M x)
      have p1 : PrintedRecord P z D₁ out :=
        ⟨0,1,_,w,fun i hi => (u _ hi).symm ▸ xL,rfl⟩
      obtain ⟨m,n,r,h,all,eq⟩ := (output_range P z D₂ out).mp
        (move out ((output_range P z D₁ out).mpr p1))
      obtain ⟨_,e,rp⟩ := payload_readback raw w h eq
      subst n r
      exact (u _ (zero_in_one M)) ▸ all _ (zero_in_one M)
    exact fun x => ⟨helper (fun y => (R y).mp) x,helper (fun y => (R y).mpr) x⟩
  · intro h x
    rw [outputRange,outputRange,output_range,output_range]
    constructor
    · rintro ⟨m,n,w,g,a,e⟩
      exact ⟨m,n,w,g,fun i hi => (h _).mp (a i hi),e⟩
    · rintro ⟨m,n,w,g,a,e⟩
      exact ⟨m,n,w,g,fun i hi => (h _).mpr (a i hi),e⟩

/-- Any output cylinder contains an actual nonreserved printed bottom
    record with label above a prescribed bound. The empty-word records
    can therefore be reserved without weakening local extension. -/
theorem arbitrarily_late_nonempty {P K z D x : M.obj} (raw : IU311Internal.Raw M P K)
    (hx : M.mem x (IU311Internal.Cantor M)) (width lower : N M) :
    ∃ m : N M, lower ≤ m ∧ ∃ w, Word (1 : N M) w ∧
      outputRange P z D (payload P m 1 w) ∧
      IU311Internal.Near M width x (payload P m 1 w) ∧
      ∀ k, payload P m 1 w ≠ payload P k 0 M.empty := by
  obtain ⟨m,l,h⟩ := dense_raw_payloads raw hx width lower
  have d : letters z D (dummy M).v := ⟨0,(congrArg Real.v (name_read_dummy z D)).symm⟩
  obtain ⟨w,v⟩ := single_letter_word d
  refine ⟨m,l,_,w,(output_range P z D _).mpr ⟨m,1,_,w,fun i hi => (v _ hi).symm ▸ d,rfl⟩,
    h _ _,fun _ => reserved_ne_nonempty raw w nz⟩

end IU4101BottomRecords
