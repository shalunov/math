import IU862NativeRationalOuterMeasure

/-! Exact finite outer splits and the Carathéodory identity on each
literal clopen generator. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

def TapeMeet (M : Model.{u}) (E A : M.obj) := collect M fun x => M.mem x E ∧ M.mem x A

theorem tapeMeet_spec (E A x : M.obj) :
    M.mem x (TapeMeet M E A) ↔ M.mem x E ∧ M.mem x A :=
  collect_spec _ (sep _ ((V.root M).mem (V.const _))) _

variable {Γ : Type u} {C : Ctx M Γ}

theorem vTapeMeet {E A : Γ → M.obj} (de : V C E) (da : V C A) :
    V C (fun t => TapeMeet M (E t) (A t)) := by
  apply V.spec (r:=fun t F => ∀ x, M.mem x F ↔ M.mem x (E t) ∧ M.mem x (A t))
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff ((x.mem de.up.up).and (x.mem da.up.up))
  · exact fun t F => ⟨fun h => M.ext _ _ fun x => (h x).trans (tapeMeet_spec _ _ x).symm,
      by rintro rfl; exact tapeMeet_spec _ _⟩

theorem vClopenDiff {E A : Γ → M.obj} (de : V C E) (da : V C A) :
    V C (fun t => ClopenDiff M (E t) (A t)) := by
  apply V.spec (r:=fun t F => ∀ x, M.mem x F ↔ M.mem x (E t) ∧ ¬ M.mem x (A t))
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff ((x.mem de.up.up).and (x.mem da.up.up).neg)
  · exact fun t F => ⟨fun h => M.ext _ _ fun x => (h x).trans (clopenDiff_spec _ _ x).symm,
      by rintro rfl; exact clopenDiff_spec _ _⟩

theorem outer_cover_binary {v A B : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (a : M.sub A (IU882.C M)) (b : M.sub B (IU882.C M)) :
    M.sub (OuterCandidate M v (TapeUnion M A B))
      (CutAdd M (OuterCandidate M v A) (OuterCandidate M v B)) := by
  intro x hx
  obtain ⟨px,r,pr,xr,all⟩ := (outer_spec _ _ _).mp hx
  let L := CutAdd M (OuterCandidate M v A) (OuterCandidate M v B)
  have l := cutAdd_mem (outer_candidate_mem v A) (outer_candidate_mem v B)
  apply Classical.byContradiction
  intro no
  have notq : ¬ cutHas L (qRead M x) := by rwa [cutHas,qCode_read px]
  obtain ⟨ε,eq⟩ := choose_sum_slack ((fractionOrder_cmp_read px pr).mp xr)
  let δ := Rem ε (S 0)
  obtain ⟨U,cu,bu⟩ := outer_approach_open w a δ
  obtain ⟨V,cv,bv⟩ := outer_approach_open w b δ
  have ok : OpenAbove M (TapeUnion M A B) (TapeUnion M U V) :=
    ⟨tapeUnion_open cu.1 cv.1,tapeUnion_mono cu.2 cv.2⟩
  have e := numeric_open_subadd w cu.1 cv.1 r (all _ ok)
  have ap := cut_add_mono (numeric_open_mem w.1) (numeric_open_mem w.1)
    (cutAdd_mem (outer_candidate_mem v A) (rationalCut_mem δ))
    (cutAdd_mem (outer_candidate_mem v B) (rationalCut_mem δ)) bu bv r e
  have mA := outer_candidate_mem v A
  have mB := outer_candidate_mem v B
  have mδ := rationalCut_mem δ
  have reorder : CutAdd M (CutAdd M (OuterCandidate M v A) (RationalCut M δ))
      (CutAdd M (OuterCandidate M v B) (RationalCut M δ)) = CutAdd M L (RationalCut M ε) := by
    change CutAdd M (CutAdd M (OuterCandidate M v A) (RationalCut M (Rem ε (S 0))))
      (CutAdd M (OuterCandidate M v B) (RationalCut M (Rem ε (S 0)))) = _
    rw [← cut_add_assoc (cutAdd_mem mA mδ) mB mδ,cut_add_rotate mA mδ mB,
      cut_add_assoc l mδ mδ,rem_cut_split ε 0,rationalCut_congr (rem_zero ε)]
  rw [reorder] at ap
  exact cut_slack_not_above l notq eq (by rwa [cutHas,qCode_read pr])

theorem numeric_open_disjoint_add {v E F : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : ModelOpen M E) (f : ModelOpen M F) (dis : ∀ x, ¬ (M.mem x E ∧ M.mem x F)) :
    CanonicalOpenMass M v (TapeUnion M E F) =
      CutAdd M (CanonicalOpenMass M v E) (CanonicalOpenMass M v F) := by
  apply M.ext
  intro x
  refine ⟨numeric_open_subadd w e f x,?_⟩
  intro h
  have vE := numeric_open_mem (E:=E) w.1
  have vF := numeric_open_mem (E:=F) w.1
  have qx := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem vE vF)).1 _ h)
  let q := qRead M x
  have a : cutHas (CutAdd M (CanonicalOpenMass M v E) (CanonicalOpenMass M v F)) q := by rwa [cutHas,qx]
  rcases (cutAdd_has vE vF _).mp a with a|a|⟨b,c,hb,hc,lt⟩
  · exact numeric_open_mono w (fun y d => (tapeUnion_spec _ _ _).mpr (.inl d)) x (by rwa [cutHas,qx] at a)
  · exact numeric_open_mono w (fun y d => (tapeUnion_spec _ _ _).mpr (.inr d)) x (by rwa [cutHas,qx] at a)
  · obtain ⟨i,bi⟩ := (open_content_has _ _ _).mp hb
    obtain ⟨j,cj⟩ := (open_content_has _ _ _).mp hc
    let X := OpenTile M E i
    let Y := OpenTile M F j
    have xx := openTile_clopen E i
    have yy := openTile_clopen F j
    have xxm := w.1.2 _ ((clopenSpace_spec _).mpr xx)
    have yym := w.1.2 _ ((clopenSpace_spec _).mpr yy)
    have p : Partition2 M (TapeUnion M X Y) X Y :=
      ⟨tapeUnion_spec _ _,fun r ⟨rx,ry⟩ => dis r ⟨openTile_sub E i _ rx,openTile_sub F j _ ry⟩⟩
    have j' := (cutAdd_has xxm yym q).mpr (.inr (.inr ⟨b,c,bi,cj,lt⟩))
    have j'' : M.mem x (read M v (TapeUnion M X Y)) := by
      rw [w.2.2.2 _ _ _ p xx yy,cutOperator_read false xxm yym]
      rwa [cutHas,qx] at j'
    exact numeric_open_mono w (tapeUnion_mono (openTile_sub E i) (openTile_sub F j)) x
      (by rwa [numeric_open_clopen w (tapeUnion_clopen xx yy)])

theorem meet_open_clopen {U A : M.obj} (u : ModelOpen M U) (a : InternallyClopen M A) :
    ModelOpen M (TapeMeet M U A) := by
  refine ⟨fun _ h => u.1 _ ((tapeMeet_spec _ _ _).mp h).1,?_⟩
  intro x h
  obtain ⟨xu,xa⟩ := (tapeMeet_spec _ _ _).mp h
  obtain ⟨i,p⟩ := u.2 x xu
  obtain ⟨j,q⟩ := tapeLocal_open a.2.choose_spec x xa
  exact ⟨plus i j,fun y e => (tapeMeet_spec _ _ _).mpr
    ⟨p y (tape_prefix_lower e (leP _ _)),q y (tape_prefix_lower e (leQ _ _))⟩⟩

theorem diff_open_clopen {U A : M.obj} (u : ModelOpen M U) (a : InternallyClopen M A) :
    ModelOpen M (ClopenDiff M U A) := by
  refine ⟨fun _ h => u.1 _ ((clopenDiff_spec _ _ _).mp h).1,?_⟩
  intro x h
  obtain ⟨xu,xa⟩ := (clopenDiff_spec _ _ _).mp h
  obtain ⟨i,p⟩ := u.2 x xu
  obtain ⟨j,q⟩ := tapeLocal_closed a.2.choose_spec x xa
  exact ⟨plus i j,fun y e => (clopenDiff_spec _ _ _).mpr
    ⟨p y (tape_prefix_lower e (leP _ _)),q y (tape_prefix_lower e (leQ _ _))⟩⟩

def Caratheodory (M : Model.{u}) (o A : M.obj) :=
  M.sub A (IU882.C M) ∧ ∀ E, M.sub E (IU882.C M) →
    M.sub (CutAdd M (read M o (TapeMeet M E A)) (read M o (ClopenDiff M E A))) (read M o E)

theorem dCaratheodory {o A : Γ → M.obj} (dO : V C o) (dA : V C A) :
    D C (fun t => Caratheodory M (o t) (A t)) := by
  apply D.and (dSub dA (V.const _))
  apply D.all
  let e := V.last C
  exact (dSub e (V.const _)).imp (dSub
    (vCutOp false (dO.up.rd (vTapeMeet e dA.up)) (dO.up.rd (vClopenDiff e dA.up))) (dO.up.rd e))

theorem clopen_caratheodory {v A : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (a : InternallyClopen M A) : Caratheodory M (OuterLaw M v) A := by
  refine ⟨a.1,?_⟩
  intro E s
  let L := OuterCandidate M v E
  let P := OuterCandidate M v (TapeMeet M E A)
  let Q := OuterCandidate M v (ClopenDiff M E A)
  have ee := (M.power_spec _ _).mpr s
  have tt := (M.power_spec _ _).mpr (fun x h => s x ((tapeMeet_spec E A x).mp h).1)
  have dd := (M.power_spec _ _).mpr (fun x h => s x ((clopenDiff_spec E A x).mp h).1)
  simp only [at_read (outerLaw_graph v) ee,at_read (outerLaw_graph v) tt,at_read (outerLaw_graph v) dd]
  change M.sub (CutAdd M P Q) L
  intro x h
  apply Classical.byContradiction
  intro no
  have qp := (((numerical_cut_spec _).mp (cutAdd_mem (outer_candidate_mem v _) (outer_candidate_mem v _))).1 _ h)
  let q := qRead M x
  have hq : cutHas (CutAdd M P Q) q := by rwa [cutHas,qCode_read qp]
  have l : M.mem L (NumberCuts M) := outer_candidate_mem v E
  have absent : ¬ cutHas L q := by rwa [cutHas,qCode_read qp]
  obtain ⟨r,rr,qr⟩ := numerical_cut_round (cutAdd_mem (outer_candidate_mem v _) (outer_candidate_mem v _)) hq
  obtain ⟨ε,eps⟩ := choose_sum_slack qr
  obtain ⟨U,c,H⟩ := outer_approach_open w s ε
  have a₁ := meet_open_clopen c.1 a
  have a₂ := diff_open_clopen c.1 a
  have sub₁ : M.sub (TapeMeet M E A) (TapeMeet M U A) := by
    intro t ht
    rw [tapeMeet_spec] at ht ⊢
    exact ⟨c.2 _ ht.1,ht.2⟩
  have sub₂ : M.sub (ClopenDiff M E A) (ClopenDiff M U A) := by
    intro t ht
    rw [clopenDiff_spec] at ht ⊢
    exact ⟨c.2 _ ht.1,ht.2⟩
  have eU : TapeUnion M (TapeMeet M U A) (ClopenDiff M U A) = U := by
    apply M.ext
    intro x
    simp only [tapeUnion_spec,tapeMeet_spec,clopenDiff_spec]
    exact ⟨fun a => a.elim And.left And.left,fun h => by
      by_cases v : M.mem x A
      · exact .inl ⟨h,v⟩
      · exact .inr ⟨h,v⟩⟩
  have exactAdd := numeric_open_disjoint_add w a₁ a₂ (fun x ⟨h,g⟩ =>
    ((clopenDiff_spec _ _ _).mp g).2 ((tapeMeet_spec _ _ _).mp h).2)
  rw [eU] at exactAdd
  have z := cut_add_mono (outer_candidate_mem v (TapeMeet M E A)) (outer_candidate_mem v (ClopenDiff M E A))
    (numeric_open_mem w.1) (numeric_open_mem w.1)
    (outer_directed_lower w.1 ⟨a₁,sub₁⟩) (outer_directed_lower w.1 ⟨a₂,sub₂⟩) _ rr
  rw [← exactAdd] at z
  exact cut_slack_not_above l absent eps (H _ z)

end IU862.Native.Arithmetic
end
