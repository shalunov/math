import IU4101BottomCoverage

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomWords IU4101BottomRecords
  IU4101BottomExtension IU4101BottomCoverage Classical
noncomputable section
namespace IU4101BottomFiniteCode
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def printedIndex (P z X r : M.obj) :=
  pick 0 (TraceP.Least (fun i => r = outputAt P z X i))

theorem printed_index_code {P z X r : Γ → M.obj} (dP : V A P) (dz : V A z) (dX : V A X)
    (dr : V A r) : Num A (fun t => printedIndex (P t) (z t) (X t) (r t)) := by
  unfold printedIndex TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  apply D.and (dr.up.eq (output_at_code dP.up dz.up dX.up k))
  apply D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt k.up).imp (dr.up.up.eq (output_at_code dP.up.up dz.up.up dX.up.up j)).neg

theorem printed_index_exact {P z X r : M.obj} (p : PrintedRecord P z X r) :
    r = outputAt P z X (printedIndex P z X r) := by
  obtain ⟨i,e⟩ := (output_range P z X r).mpr p
  rw [(output_stream_spec _ _ _).2] at e
  have any : ∃ j : N M, r = outputAt P z X j := ⟨i,e⟩
  obtain ⟨n,s⟩ := TraceP.least_exists
    ((V.const r).eq (output_at_code (V.const P) (V.const z) (V.const X) (Num.norm (V.root M)))) any
  have ez : printedIndex P z X r = n :=
    pick_spec s fun _ s' => anti (TraceP.Least.le s' s.1) (TraceP.Least.le s s'.1)
  rw [ez]
  exact s.1

def isSlot (w i : N M) := ∃ j : N M, j < lo w ∧ lo (look w j) = i

theorem is_slot_code {w i : Γ → N M} (dw : Num A w) (di : Num A i) :
    D A (fun t => isSlot (w t) (i t)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  exact (j.lt dw.up.lo).and ((dw.up.look j).lo.eq di.up)

def slotSet (w : N M) :=
  IU311Internal.cut M M.omega (fun i => isSlot w (asN M i))

theorem slot_set_code {w : Γ → N M} (dw : Num A w) : V A (fun t => slotSet (w t)) :=
  IU311Internal.vCut (V.const _) (is_slot_code dw.up (Num.norm (V.last A)))

theorem slot_set_iff (w : N M) (i : M.obj) :
    M.mem i (slotSet w) ↔ M.mem i M.omega ∧ isSlot w (asN M i) :=
  IU311Internal.mem_cut _ (is_slot_code (Num.const w) (Num.norm (V.root M))) i

def position (w i : N M) :=
  pick 0 (TraceP.Least (fun j => j < lo w ∧ lo (look w j) = i))

theorem position_code {w i : Γ → N M} (dw : Num A w) (di : Num A i) :
    Num A (fun t => position (w t) (i t)) := by
  unfold position TraceP.Least
  apply Num.pick
  let j := Num.norm (V.last A)
  let h (n : Num A.up (fun a => asN M a.2)) :=
    (n.lt dw.up.lo).and ((dw.up.look n).lo.eq di.up)
  apply D.and (h j)
  apply D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt j.up).imp ((k.lt dw.up.up.lo).and ((dw.up.up.look k).lo.eq di.up.up)).neg

theorem position_found {w i : N M} (h : isSlot w i) :
    position w i < lo w ∧ lo (look w (position w i)) = i := by
  let j := Num.norm (V.root M)
  obtain ⟨n,a⟩ := TraceP.least_exists ((j.lt (Num.const w).lo).and
    (((Num.const w).look j).lo.eq (Num.const i))) h
  have e : position w i = n :=
    pick_spec a fun _ a' => anti (TraceP.Least.le a' a.1) (TraceP.Least.le a a'.1)
  rw [e]
  exact a.1

def placed (P z X : M.obj) (w : N M) (i : M.obj) :=
  outputAt P z X (hi (look w (position w (asN M i))))

theorem placed_code {P z X i : Γ → M.obj} {w : Γ → N M} (dP : V A P) (dz : V A z)
    (dX : V A X) (di : V A i) (dw : Num A w) :
    V A (fun t => placed (P t) (z t) (X t) (w t) (i t)) :=
  output_at_code dP dz dX (dw.look (position_code dw (Num.norm di))).hi

def markOf (P z X : M.obj) (w : N M) :=
  IU311Internal.tab M (slotSet w) (placed P z X w)

theorem mark_of_code {P z X : Γ → M.obj} {w : Γ → N M} (dP : V A P) (dz : V A z)
    (dX : V A X) (dw : Num A w) : V A (fun t => markOf (P t) (z t) (X t) (w t)) :=
  IU311Internal.vTab (slot_set_code dw) (placed_code dP.up dz.up dX.up (V.last A) dw.up)

theorem mark_of_spec (P z X : M.obj) (w : N M) :
    IU311Internal.On M (slotSet w) (markOf P z X w) ∧
    ∀ i, M.mem i (slotSet w) → read M (markOf P z X w) i = placed P z X w i :=
  IU311Internal.tab_spec _ (placed_code (V.const P) (V.const z) (V.const X) (V.root M) (Num.const w))

/-- Every actual internal finite mark has one numeric code on its
    exact finite slot domain; no external list or local set choice. -/
theorem encode_mark {P z X domain a x : M.obj} (dnum : M.sub domain M.omega)
    (mark : RecordMark P z X domain a x) :
    ∃ w : N M, slotSet w = a ∧ markOf P z X w = x := by
  obtain ⟨n,p,roster⟩ := IU311Internal.finite_roster mark.small
  let src (j : N M) := read M p j.v
  let f (j : N M) := cp (asN M (src j)) (printedIndex P z X (read M x (src j)))
  have inf : Inside f := by
    let j := Num.norm (V.root M)
    let s := (V.const p).rd j.v
    exact graph_exists ((Num.norm s).cp (printed_index_code (V.const P) (V.const z) (V.const X)
      ((V.const x).rd s)))
  let w := tab n f
  have len : lo w = n := lo_tab _ _
  have source (j : N M) (jn : j < n) : M.mem (src j) a :=
    (roster.range _).mpr ⟨j.v,jn,rfl⟩
  have num (j : N M) (jn : j < n) : M.mem (src j) M.omega :=
    dnum _ (mark.sub _ (source j jn))
  have src_as (j : N M) (jn : j < n) : (asN M (src j)).v = src j :=
    congrArg N.v (asN_v (⟨_,num j jn⟩ : N M))
  have see (j : N M) (jn : j < n) :
      lo (look w j) = asN M (src j) ∧
      hi (look w j) = printedIndex P z X (read M x (src j)) := by
    change lo (look (tab n f) j) = _ ∧ hi (look (tab n f) j) = _
    rw [look_tab inf jn]
    exact ⟨lo_cp _ _,hi_cp _ _⟩
  have exactSlots : slotSet w = a := by
    apply M.ext
    intro i
    rw [slot_set_iff]
    constructor
    · rintro ⟨iw,j,jw,r⟩
      have jn : j < n := len ▸ jw
      have ec := congrArg N.v ((see j jn).1.symm.trans r)
      rw [src_as j jn,show (asN M i).v = i from congrArg N.v (asN_v (⟨_,iw⟩ : N M))] at ec
      exact ec ▸ source j jn
    · intro ia
      have iw := dnum i (mark.sub _ ia)
      obtain ⟨k,kn,eq⟩ := (roster.range i).mp ia
      let j : N M := ⟨k,IU311Internal.bounded_nat n k kn⟩
      have jn : j < n := kn
      exact ⟨iw,j,len.symm ▸ jn,(see j jn).1.trans (congrArg (asN M) eq)⟩
  refine ⟨w,exactSlots,?_⟩
  apply IU311Internal.On.ext ((exactSlots ▸ (mark_of_spec P z X w).1)) mark.array.1
  intro i ia
  have iw := dnum i (mark.sub _ ia)
  have iin : M.mem i (slotSet w) := exactSlots.symm ▸ ia
  have found := position_found ((slot_set_iff w i).mp iin).2
  let j := position w (asN M i)
  have jn : j < n := len ▸ found.1
  have se := see j jn
  have ec := congrArg N.v (se.1.symm.trans found.2)
  rw [src_as j jn,show (asN M i).v = i from congrArg N.v (asN_v (⟨_,iw⟩ : N M))] at ec
  rw [(mark_of_spec P z X w).2 _ iin,placed]
  change outputAt P z X (hi (look w j)) = read M x i
  rw [se.2,ec]
  exact (printed_index_exact (mark.names _ ia)).symm

theorem output_range_code {P z X r : Γ → M.obj} (dP : V A P) (dz : V A z)
    (dX : V A X) (dr : V A r) : D A (fun t => PrintedRecord (P t) (z t) (X t) (r t)) := by
  apply D.congr (_ : D A (fun t => outputRange (P t) (z t) (X t) (r t)))
    (fun _ => output_range _ _ _ _)
  apply D.exN
  exact dr.up.eq ((stream_code dP.up dz.up dX.up).rd (Num.norm (V.last A)).v)

theorem inj_code {a x : Γ → M.obj} (da : V A a) (dx : V A x) :
    D A (fun t => IU311Internal.Injects M (a t) (x t)) := by
  unfold IU311Internal.Injects
  apply D.all
  apply D.all
  let i := (V.last A).up
  let j := V.last A.up
  exact (i.mem da.up.up).imp ((j.mem da.up.up).imp
    (((dx.up.up.rd i).eq (dx.up.up.rd j)).imp (i.eq j)))

theorem record_mark_code {P z X domain a x : Γ → M.obj}
    (dP : V A P) (dz : V A z) (dX : V A X) (dd : V A domain) (da : V A a) (dx : V A x) :
    D A (fun t => RecordMark (P t) (z t) (X t) (domain t) (a t) (x t)) := by
  have c : D A (fun t => IU311Internal.Small M (a t) ∧
      M.sub (a t) (domain t) ∧ IU311Internal.ArrayOn M (a t) (x t) ∧
      IU311Internal.Injects M (a t) (x t) ∧
      ∀ i, M.mem i (a t) → PrintedRecord (P t) (z t) (X t) (read M (x t) i)) := by
    apply D.and (IU311Internal.dSmall da)
    apply D.and (IU311Internal.dSub da dd)
    apply D.and (IU311Internal.dArray da dx)
    apply D.and (inj_code da dx)
    apply D.all
    exact ((V.last A).mem da.up).imp
      (output_range_code dP.up dz.up dX.up (dx.up.rd (V.last A)))
  exact c.congr fun _ => ⟨fun ⟨h,i,j,k,p⟩ => ⟨h,i,j,k,p⟩,
    fun h => ⟨h.small,h.sub,h.array,h.inj,h.names⟩⟩

open IU4101AnchoredBoard

def Stage (P z X Q : M.obj) (i w v : N M) : Prop :=
  let a := slotSet w
  let x := markOf P z X w
  let c := slotSet v
  let y := markOf P z X v
  RecordMark P z X (tailDomain M) c y ∧ M.sub a c ∧ M.sub x y ∧
    M.mem (S i).v c ∧ M.mem (outputAt P z X i) (IU311Internal.Values M y) ∧
    ∀ b, IU311Internal.Fits M (tailDomain M) y b → M.mem b (read M Q i.v)

theorem values_code {x r : Γ → M.obj} (dx : V A x) (dr : V A r) :
    D A (fun t => M.mem (r t) (IU311Internal.Values M (x t))) := by
  apply D.congr (_ : D A (fun t => M.mem (r t) (IU311Internal.Cantor M) ∧
    ∃ i, M.atPair (x t) i (r t))) (fun _ => (IU311Internal.mem_values _ _).symm)
  apply D.and (dr.mem (V.const _))
  apply D.ex
  exact ((V.last A).ord dr.up).mem dx.up

theorem stage_code {P z X Q : Γ → M.obj} {i w v : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q)
    (di : Num A i) (dw : Num A w) (dv : Num A v) :
    D A (fun t => Stage (P t) (z t) (X t) (Q t) (i t) (w t) (v t)) := by
  let da := slot_set_code dw
  let dx := mark_of_code dP dz dX dw
  let dc := slot_set_code dv
  let dy := mark_of_code dP dz dX dv
  apply D.and (record_mark_code dP dz dX (V.const _) dc dy)
  apply D.and (IU311Internal.dSub da dc)
  apply D.and (IU311Internal.dSub dx dy)
  apply D.and (di.s.v.mem dc)
  apply D.and (values_code dy (output_at_code dP dz dX di))
  apply D.all
  exact (IU311Internal.dFits (V.const _) dy.up (V.last A)).imp
    ((V.last A).mem ((dQ.rd di.v).up))

theorem stage_exists {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (h : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w)) (i : N M) :
    ∃ v, Stage P z X Q i w v := by
  have hrecord : PrintedRecord P z X (outputAt P z X i) :=
    (output_range P z X _).mp ⟨i,((output_stream_spec P z X).2 i).symm⟩
  obtain ⟨c,y,k,ac,xy,cover,rng,force⟩ := actual_bottom_step raw good h hrecord i i
  obtain ⟨v,s,m⟩ := encode_mark
    (fun i h => ((IU311Internal.mem_finiteComplement _ _).mp h).1) k
  refine ⟨v,?_⟩
  unfold Stage
  dsimp only
  rw [s,m]
  exact ⟨k,ac,xy,cover,rng,force⟩

def chooseStage (P z X Q : M.obj) (i w : N M) :=
  pick 0 (TraceP.Least (fun v => Stage P z X Q i w v))

theorem choose_stage_code {P z X Q : Γ → M.obj} {i w : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q) (di : Num A i) (dw : Num A w) :
    Num A (fun t => chooseStage (P t) (z t) (X t) (Q t) (i t) (w t)) := by
  unfold chooseStage TraceP.Least
  apply Num.pick
  let v := Num.norm (V.last A)
  apply D.and (stage_code dP.up dz.up dX.up dQ.up di.up dw.up v)
  apply D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt v.up).imp (stage_code dP.up.up dz.up.up dX.up.up dQ.up.up di.up.up dw.up.up j).neg

theorem chosen_stage {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (h : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w)) (i : N M) :
    Stage P z X Q i w (chooseStage P z X Q i w) := by
  obtain ⟨v,p⟩ := TraceP.least_exists (stage_code (V.const P) (V.const z) (V.const X) (V.const Q)
    (Num.const i) (Num.const w) (Num.norm (V.root M))) (stage_exists raw good h i)
  have e : chooseStage P z X Q i w = v :=
    pick_spec p fun _ p' => anti (TraceP.Least.le p' p.1) (TraceP.Least.le p p'.1)
  rw [e]
  exact p.1

def plan (P z X Q : M.obj) (w : N M) := iter w (chooseStage P z X Q)

theorem plan_inside (P z X Q : M.obj) (w : N M) : Inside (plan P z X Q w) := by
  apply graph_exists
  exact Num.iter (s:=fun _ => chooseStage P z X Q) (Num.const w) (Num.norm (V.root M))
    (choose_stage_code (V.const P) (V.const z) (V.const X) (V.const Q)
      (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up)))

theorem plan_code {P z X Q : Γ → M.obj} {w : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q) (dw : Num A w) :
    FnV A (fun t => plan (P t) (z t) (X t) (Q t) (w t)) := by
  change Num A.up (fun t => plan (P t.1) (z t.1) (X t.1) (Q t.1) (w t.1) (asN M t.2))
  exact Num.iter (s:=fun (t : Γ × M.obj) => chooseStage (P t.1) (z t.1) (X t.1) (Q t.1)) dw.up
    (Num.norm (V.last A)) (choose_stage_code dP.up.up.up dz.up.up.up dX.up.up.up dQ.up.up.up
      (Num.norm (V.last A.up)).up (Num.norm (V.last A.up.up)))

theorem plan_actual {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (init : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w)) :
    (∀ n, RecordMark P z X (tailDomain M) (slotSet (plan P z X Q w n))
      (markOf P z X (plan P z X Q w n))) ∧
      ∀ n, Stage P z X Q n (plan P z X Q w n) (plan P z X Q w (S n)) := by
  have step : Step (chooseStage P z X Q) := fun i w => choose_stage_code (V.const P) (V.const z)
    (V.const X) (V.const Q) i w
  have law (n : N M) : RecordMark P z X (tailDomain M) (slotSet (plan P z X Q w n))
      (markOf P z X (plan P z X Q w n)) := by
    apply D.ind (r:=fun n => RecordMark P z X (tailDomain M) (slotSet (plan P z X Q w n))
      (markOf P z X (plan P z X Q w n))) _ _ _ n
    · let f := (FnV.fixed (plan_inside P z X Q w)).call (Num.norm (V.root M))
      exact record_mark_code (V.const P) (V.const z) (V.const X) (V.const _) (slot_set_code f)
        (mark_of_code (V.const P) (V.const z) (V.const X) f)
    · unfold plan
      rwa [iter_zero _ step]
    · intro n hn
      unfold plan
      rw [iter_succ _ step]
      exact (chosen_stage raw good hn n).1
  refine ⟨law,fun n => ?_⟩
  unfold plan
  rw [iter_succ _ step]
  exact chosen_stage raw good (law n) n

theorem plan_mono {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (init : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w))
    {i j : N M} (ij : i ≤ j) :
    M.sub (slotSet (plan P z X Q w i)) (slotSet (plan P z X Q w j)) ∧
    M.sub (markOf P z X (plan P z X Q w i)) (markOf P z X (plan P z X Q w j)) := by
  have act := (plan_actual raw good init).2
  let f := plan P z X Q w
  apply D.ind (r:=fun j => i ≤ j → M.sub (slotSet (f i)) (slotSet (f j)) ∧
    M.sub (markOf P z X (f i)) (markOf P z X (f j))) _ _ _ j ij
  · let q := Num.norm (V.root M)
    let t := (FnV.fixed (plan_inside P z X Q w)).call q
    exact ((Num.const i).le q).imp ((IU311Internal.dSub (V.const _) (slot_set_code t)).and
      (IU311Internal.dSub (V.const _) (mark_of_code (V.const P) (V.const z) (V.const X) t)))
  · rintro (rfl|l)
    · exact ⟨fun _ p => p,fun _ p => p⟩
    · exact (lt0 _ l).elim
  · intro n ih il
    rcases il with rfl|l
    · exact ⟨fun _ p => p,fun _ p => p⟩
    · have u := ih (ltS.mp l)
      exact ⟨fun a h => (act n).2.1 _ (u.1 a h),fun x h => (act n).2.2.1 _ (u.2 x h)⟩

def finalValue (P z X Q : M.obj) (w : N M) (i : M.obj) :=
  read M (markOf P z X (plan P z X Q w (S (pred (asN M i))))) i

theorem final_value_code {P z X Q i : Γ → M.obj} {w : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q) (di : V A i) (dw : Num A w) :
    V A (fun t => finalValue (P t) (z t) (X t) (Q t) (w t) (i t)) :=
  (mark_of_code dP dz dX ((plan_code dP dz dX dQ dw).call
    (Num.norm di).pred.s)).rd di

def finalBoard (P z X Q : M.obj) (w : N M) :=
  IU311Internal.tab M (tailDomain M) (finalValue P z X Q w)

theorem final_board_code {P z X Q : Γ → M.obj} {w : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q) (dw : Num A w) :
    V A (fun t => finalBoard (P t) (z t) (X t) (Q t) (w t)) :=
  IU311Internal.vTab (V.const _) (final_value_code dP.up dz.up dX.up dQ.up (V.last A) dw.up)

theorem final_board_reads (P z X Q : M.obj) (w : N M) :
    IU311Internal.On M (tailDomain M) (finalBoard P z X Q w) ∧
      ∀ i, M.mem i (tailDomain M) →
        read M (finalBoard P z X Q w) i = finalValue P z X Q w i :=
  IU311Internal.tab_spec _ (final_value_code (V.const P) (V.const z) (V.const X) (V.const Q)
    (V.root M) (Num.const w))

theorem positive_cases {i : M.obj} (hi : M.mem i (tailDomain M)) :
    ∃ k : N M, i = (S k).v := by
  let x : N M := ⟨i,((IU311Internal.mem_finiteComplement _ _).mp hi).1⟩
  rcases casesN x with e|⟨y,e⟩
  · have zz : i = M.empty := congrArg N.v e
    exact (tail_not_zero M (zz ▸ hi)).elim
  · exact ⟨y,congrArg N.v e⟩

/-- After genuine internally indexed least-extension recursion the
    total tail board is an injective enumeration of all printed
    bottom records and meets every actual test. -/
theorem completed_bottom_board {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (init : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w)) :
    let B := finalBoard P z X Q w
    IU311Internal.ArrayOn M (tailDomain M) B ∧
    IU311Internal.Injects M (tailDomain M) B ∧
    IU311Internal.Pass M Q B ∧
    ∀ r, M.mem r (IU311Internal.Values M B) ↔ PrintedRecord P z X r := by
  let B := finalBoard P z X Q w
  let f := plan P z X Q w
  let G := markOf P z X
  have a := final_board_reads P z X Q w
  obtain ⟨legal,stage⟩ := plan_actual raw good init
  have mono (i j : N M) (ij : i ≤ j) :
      M.sub (slotSet (f i)) (slotSet (f j)) ∧ M.sub (G (f i)) (G (f j)) :=
    plan_mono raw good init ij
  have rd (k : N M) :
      read M B (S k).v = read M (G (f (S k))) (S k).v := by
    rw [a.2 _ (positive_slot k)]
    unfold finalValue
    rw [asN_v]
    simp [G,f]
  have atMax (k l : N M) :
      ∃ m, k ≤ m ∧ l ≤ m := by
    rcases total k l with h|h
    · exact ⟨l,h,refl _⟩
    · exact ⟨k,refl _,le_of_lt h⟩
  have sync (j : N M) (i : M.obj) (hin : M.mem i (slotSet (f j))) :
      read M B i = read M (G (f j)) i := by
    have id : M.mem i (tailDomain M) := (legal j).sub _ hin
    obtain ⟨k,rfl⟩ := positive_cases id
    have kcover := (stage k).2.2.2.1
    obtain ⟨m,jm,km⟩ := atMax j (S k)
    have r₁ := covers_old_slot (mono j m jm).1 (mono j m jm).2 (legal j).array (legal m).array hin
    have r₂ := covers_old_slot (mono (S k) m km).1 (mono (S k) m km).2
      (legal (S k)).array (legal m).array kcover
    exact (rd k).trans (r₂.2.symm.trans r₁.2)
  have arr : IU311Internal.ArrayOn M (tailDomain M) B := by
    refine ⟨a.1,fun i hi => ?_⟩
    obtain ⟨k,rfl⟩ := positive_cases hi
    rw [rd k]
    exact (legal (S k)).array.2 _ (stage k).2.2.2.1
  have all (j : N M) : M.sub (G (f j)) B := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := ((legal j).array.1 _).mp hp
    exact (arr.1 _).mpr ⟨i,(legal j).sub _ hi,congrArg (M.ordered i) (sync j i hi).symm⟩
  refine ⟨arr,?_,fun j => (stage j).2.2.2.2.2 _ ⟨arr,all (S j)⟩,fun r => ?_⟩
  · intro i j hi hj e
    obtain ⟨k,rfl⟩ := positive_cases hi
    obtain ⟨l,rfl⟩ := positive_cases hj
    obtain ⟨m,km,lm⟩ := atMax (S k) (S l)
    have ik := (mono (S k) m km).1 _ (stage k).2.2.2.1
    have il := (mono (S l) m lm).1 _ (stage l).2.2.2.1
    rw [sync m _ ik,sync m _ il] at e
    exact (legal m).inj _ _ ik il e
  · constructor
    · intro h
      obtain ⟨_,i,mem⟩ := (IU311Internal.mem_values _ _).mp h
      obtain ⟨j,hj,e⟩ := (arr.1 _).mp mem
      obtain rfl := (op_inj e).1
      obtain ⟨k,rfl⟩ := positive_cases hj
      have eq := (op_inj e).2
      rw [rd k] at eq
      exact eq.symm ▸ (legal (S k)).names _ (stage k).2.2.2.1
    · intro h
      have he := printed_index_exact h
      exact he.symm ▸ covers_old_value (all (S (printedIndex P z X r)))
        (stage (printedIndex P z X r)).2.2.2.2.1

theorem zero_slots (M : Model.{u}) : slotSet (0 : N M) = M.empty := by
  apply M.ext
  intro i
  refine ⟨fun hi => ?_,fun e => (M.empty_spec _ e).elim⟩
  obtain ⟨_,j,j0,_⟩ := (slot_set_iff _ _).mp hi
  have e : cp (0 : N M) 0 = 0 := by simp [cp]
  have h : lo (0 : N M) = 0 := (congrArg lo e.symm).trans (lo_cp 0 0)
  rw [h] at j0
  exact (lt0 _ j0).elim

theorem zero_mark (P z X : M.obj) : markOf P z X 0 = M.empty := by
  have a := (mark_of_spec P z X 0).1
  have b := (empty_mark P z X M.empty).array.1
  rw [zero_slots] at a
  exact IU311Internal.On.ext a b (fun i hi => (M.empty_spec _ hi).elim)

theorem completed_from_empty {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) :
    let B := finalBoard P z X Q 0
    IU311Internal.ArrayOn M (tailDomain M) B ∧
    IU311Internal.Injects M (tailDomain M) B ∧
    IU311Internal.Pass M Q B ∧
    ∀ r, M.mem r (IU311Internal.Values M B) ↔ PrintedRecord P z X r := by
  apply completed_bottom_board raw good
  rw [zero_slots,zero_mark]
  exact empty_mark P z X (tailDomain M)

open IU4101PhysicalTopology IU4101FiniteBasis IU4101BottomBoard in
/-- On the exact physical diagram, arbitrary given signed D admits
    one chosen anchored payload bank and actual total bottom-roster
    fusion for every input. Each output reaches D, and the readback
    of its positive board slots is precisely the input's printed
    bottom records. Higher-rank roster encoding is not asserted. -/
theorem actual_bottom_fusion_into_core (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (gcore : IU4101Cantor.CodedCore M G) (core : IU4101.Core M.omega P.X B D) :
    ∃ W pools, IU311Internal.Raw M (IU311Internal.laterPools M pools)
      (IU311Internal.firstPool M pools) ∧
      ∀ r : Real M, ∀ x,
        let T := finalBoard (IU311Internal.laterPools M pools) z x (pinnedTests pools W r) 0
        let H := attachZero pools r T
        M.mem (physicalBoard P.a z c H) D ∧
          IU311Internal.Injects M (tailDomain M) T ∧
          (∀ q, M.mem q (IU311Internal.Values M T) ↔
            PrintedRecord (IU311Internal.laterPools M pools) z x q) := by
  obtain ⟨W,U,_,_,raw,actual⟩ := actual_anchored_payloads P basis za zv chart dense gcore core
  refine ⟨W,U,raw,fun r x => ?_⟩
  obtain ⟨_,_,gg,reflect⟩ := actual r
  have fused := completed_from_empty (z:=z) (X:=x) raw gg
  exact ⟨(reflect _ fused.1).mp fused.2.2.1,fused.2.1,fused.2.2.2⟩

theorem pinned_tests_code {P W : Γ → M.obj} {r : Γ → Real M}
    (dP : V A P) (dW : V A W) (dr : RV A r) :
    V A (fun t => pinnedTests (P t) (W t) (r t)) := by
  have rd := (((dP.rd (V.const (0 : N M).v))).rd dr.v)
  let db : V A (fun t => IU311Internal.oneBoard M M.empty (anchor (P t) (r t))) :=
    IU311Internal.vTab (V.const _) (RV.view rd.up).v
  unfold pinnedTests IU311Internal.pinnedBank
  exact IU311Internal.vTab (V.const M.omega)
    (IU311Internal.vTail (V.const _) (V.const _) (V.const _) db.up (dW.up.rd (V.last A)))

theorem attach_zero_code {P y : Γ → M.obj} {r : Γ → Real M}
    (dP : V A P) (dy : V A y) (dr : RV A r) :
    V A (fun t => attachZero (P t) (r t) (y t)) := by
  have rd := (((dP.rd (V.const (0 : N M).v))).rd dr.v)
  let db : V A (fun t => IU311Internal.oneBoard M M.empty (anchor (P t) (r t))) :=
    IU311Internal.vTab (V.const _) (RV.view rd.up).v
  exact IU311Internal.vGlue (V.const _) (V.const _) db dy

open IU4101PhysicalTopology IU4101FiniteBasis IU4101BottomBoard in
/-- The same bottom fusion is an actual internal graph from the old raw
    carrier to the prescribed D, with uniform names and exact record
    range in the represented tail. This is not yet a Borel reduction. -/
theorem actual_bottom_image_graph (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (gcore : IU4101Cantor.CodedCore M G) (core : IU4101.Core M.omega P.X B D) :
    ∃ (W pools g : M.obj) (r : Real M), IU4102.graph g (IU4102.el P.X) (IU4102.el D) ∧
      ∀ x, M.mem x P.X →
        let T := finalBoard (IU311Internal.laterPools M pools) z x (pinnedTests pools W r) 0
        IU4102.val g x (physicalBoard P.a z c (attachZero pools r T)) ∧
          IU311Internal.Injects M (tailDomain M) T ∧
          (∀ q, M.mem q (IU311Internal.Values M T) ↔
            PrintedRecord (IU311Internal.laterPools M pools) z x q) := by
  obtain ⟨W,pools,_,h⟩ := actual_bottom_fusion_into_core P basis za zv chart dense gcore core
  let r : Real M := tape (fun _ => 0)
  let T (x : M.obj) := finalBoard (IU311Internal.laterPools M pools) z x (pinnedTests pools W r) 0
  let f (x : M.obj) := physicalBoard P.a z c (attachZero pools r (T x))
  have t : V (base M) T :=
    final_board_code (V.const _) (V.const z) (V.root M)
      (pinned_tests_code (V.const _) (V.const _) (RV.const r)) (Num.const 0)
  have fc : V (base M) f := physical_board_code (V.const P.a) (V.const z) (V.const c)
    (attach_zero_code (V.const pools) t (RV.const r))
  obtain ⟨g,hg,e⟩ := graph_exact P.X (P:=IU4102.el D) fc (fun x _ => (h r x).1)
  exact ⟨W,pools,g,r,hg,fun x hx => ⟨(e x _).mpr ⟨hx,rfl⟩,(h r x).2⟩⟩

end IU4101BottomFiniteCode
