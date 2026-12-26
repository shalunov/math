import IU311InternalPinnedBank

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

abbrev widePattern (M : Model.{u}) (q : N M) := widerDomain M (patternDomain M q)
abbrev wideNumber (M : Model.{u}) (q : N M) := widerNumber M (patternDomain M q) (patternNumber M q)

theorem pattern_genuine (q : N M) :
    GenuineColors M (patternDomain M q) (lo q).v (patternLayout M q) := by
  intro i hi
  obtain ⟨c,j,hc,hj,rfl⟩ := (streamSlots_exact _ _).mp hi
  change M.sub (read M (streamLayout M (patternColumns M q)) (M.ordered c j)) (lo q).v ∧
    read M (streamLayout M (patternColumns M q)) (M.ordered c j) ≠ M.empty
  rw [streamLayout_read _ _ _ hc hj]
  exact ⟨((decodeShapeFamily_iff (lo q) (IU823FO.hi q) c).mp hc).1,((decodeShapeFamily_iff (lo q) (IU823FO.hi q) c).mp hc).2.1⟩

theorem wide_pattern_numbered (q : N M) :
    Injects M (widePattern M q) (wideNumber M q) ∧
    ∀ i, M.mem i (widePattern M q) → M.mem (read M (wideNumber M q) i) M.omega :=
  widerNumber_spec (empty_not_pattern q) (pattern_numbered q).1 (pattern_numbered q).2

def listAtPattern (M : Model.{u}) (ar Ops : M.obj) (q : N M) (j : M.obj) :=
  tab M (Boards M (patternDomain M q)) fun x =>
    if read M ar j = (lo q).v then observed M (lo q).v (read M Ops j) (patternDomain M q) (patternLayout M q) x
    else M.empty

theorem vListAtPattern {Γ : Type u} {A : Ctx M Γ} {ar Ops : M.obj} {q : Γ → N M} {j : Γ → M.obj}
    (hq : Num A q) (hj : V A j) : V A (fun x => listAtPattern M ar Ops (q x) (j x)) := by
  apply vTab (vBoards (vPatternDomain hq))
  exact V.ite (((V.const ar).rd hj.up).eq hq.up.lo.v)
    (vObserved hq.up.lo.v ((V.const Ops).rd hj.up) (vPatternDomain hq.up) (vPatternLayout hq.up)
      (V.last A)) (V.const _)

theorem listAtPattern_spec {ar Ops j x : M.obj} {q : N M} (hx : ArrayOn M (patternDomain M q) x) :
    read M (listAtPattern M ar Ops q j) x =
    (if read M ar j = (lo q).v then observed M (lo q).v (read M Ops j) (patternDomain M q) (patternLayout M q) x
     else M.empty) :=
  (tab_spec (Boards M (patternDomain M q)) (V.ite
    (((V.const ar).rd (V.const j)).eq (V.const (lo q).v))
    (vObserved (V.const (lo q).v) (V.const (read M Ops j)) (V.const (patternDomain M q))
      (V.const (patternLayout M q)) (V.root M)) (V.const _))).2 _ ((mem_boards _ _).mpr hx)

theorem listAtPattern_valid {I ar Ops : M.obj} (fam : Family M I ar Ops (Xh M))
    (q : N M) (j : M.obj) (hj : M.mem j I) :
    BoardList M (patternDomain M q) (listAtPattern M ar Ops q j) := by
  refine ⟨(tab_spec _ (V.ite (((V.const ar).rd (V.const j)).eq (V.const (lo q).v))
    (vObserved (V.const (lo q).v) (V.const (read M Ops j)) (V.const (patternDomain M q))
      (V.const (patternLayout M q)) (V.root M)) (V.const _))).1,fun x hx => ?_⟩
  rw [listAtPattern_spec hx]
  split
  · rename_i e
    unfold observed
    split
    · rename_i hu
      exact (fam.2.2.2 j hj).2.2 _ (e.symm ▸ hu)
    · exact empty_Xh M
  · exact empty_Xh M

theorem listAtPattern_matches {ar Ops j : M.obj} {q : N M} (e : read M ar j = (lo q).v) :
    ∀ x, ArrayOn M (patternDomain M q) x →
      read M (listAtPattern M ar Ops q j) x =
        observed M (lo q).v (read M Ops j) (patternDomain M q) (patternLayout M q) x := by
  intro x hx; rw [listAtPattern_spec hx,ite_eq_left e]

def PatternWitnessed (M : Model.{u}) (d L x : M.obj) :=
  ∀ w, M.mem w (read M L x) ↔ ∃ u, Small M u ∧ M.sub u x ∧ M.mem w (Labels M d u L)

theorem dPatternWitnessed {Γ : Type u} {A : Ctx M Γ} {d L x : Γ → M.obj}
    (hd : V A d) (hL : V A L) (hx : V A x) : D A (fun s => PatternWitnessed M (d s) (L s) (x s)) := by
  unfold PatternWitnessed
  apply D.all
  apply D.iff ((V.last A).mem (hL.rd hx).up)
  apply D.ex
  let u := V.last A.up
  exact (dSmall u).and ((dSub u hx.up.up).and
    ((V.last A).up.mem (vLabels hd.up.up u hL.up.up)))

def WidePatternTarget (M : Model.{u}) (I ar L J len O : M.obj) (q : N M) (x : M.obj) :=
  let d := patternDomain M q
  let y := fixSlots M d x
  ordPatternTarget M J len O q y ∧
  (∀ i, M.mem i I → read M ar i = (lo q).v → PatternWitnessed M d (listAtPattern M ar L q i) y) ∧
  ∀ i, M.mem i I → ¬ M.mem (read M x M.empty) (read M (listAtPattern M ar L q i) y)

theorem dWidePatternTarget {Γ : Type u} {A : Ctx M Γ} {I ar L J len O : M.obj}
    {q : Γ → N M} {x : Γ → M.obj} (hq : Num A q) (hx : V A x) :
    D A (fun t => WidePatternTarget M I ar L J len O (q t) (x t)) := by
  unfold WidePatternTarget
  let d := vPatternDomain hq
  let y := vFix d hx
  apply D.and (dOrdPatternTarget hq y)
  apply D.and
  · apply D.all
    let j := V.last A
    exact (j.mem (V.const I)).imp ((((V.const ar).rd j).eq hq.up.lo.v).imp
      (dPatternWitnessed d.up (vListAtPattern hq.up j) y.up))
  · apply D.all
    let j := V.last A
    exact (j.mem (V.const I)).imp (((hx.up.rd (V.const M.empty)).mem ((vListAtPattern hq.up j).rd y.up)).neg)

theorem lift_pattern_residual {q : N M} {P : M.obj → Prop} (ad : AD M)
    (rep : D (base M) P) (res : Residual M (patternDomain M q) M.empty P) :
    Residual M (widePattern M q) M.empty (fun x => P (fixSlots M (patternDomain M q) x)) := by
  let d := patternDomain M q
  let W := widePattern M q
  let a := M.singleton M.empty
  let sp : Split M W a d := extra_split (empty_not_pattern q)
  let Q (x : M.obj) := P (fixSlots M d x)
  have qd : D (base M) Q := by
    let z := vFix (V.const d) (V.root M)
    have p' : D (base M).up (fun t => P t.2) :=
      D.pull rep (B:=(base M).up) (r:=fun t => t.2) (by
        intro p h
        rcases h with rfl|⟨o,rfl⟩
        · exact .inl rfl
        · exact (base M).up.param o)
    exact (D.ex (r:=fun x v => v = fixSlots M d x ∧ P v)
      (((V.last (base M)).eq z.up).and p')).congr fun x =>
        ⟨fun ⟨v,h,p⟩ => by unfold Q; rw [← h]; exact p,fun p => ⟨fixSlots M d x,rfl,p⟩⟩
  apply full_FromSlices ad sp.left (wide_pattern_numbered q).1 (wide_pattern_numbered q).2 Q qd
  intro p hp
  have ap := restrict_array sp.left hp
  exact residual_tail_lift sp ap (res.mono fun x hx yes => by
    unfold Q
    rwa [fixed_glue_right sp hx.1])

theorem wide_pattern_residual {I ar L J len O : M.obj} (ad : AD M)
    (fam : Family M I ar L (Xh M)) (ord : Family M J len O M.Ordinal) (q : N M) :
    Residual M (widePattern M q) M.empty (WidePatternTarget M I ar L J len O q) := by
  let d := patternDomain M q
  let W := widePattern M q
  let a := M.singleton M.empty
  let sp : Split M W a d := extra_split (empty_not_pattern q)
  let Lq (i : M.obj) := listAtPattern M ar L q i
  have n := (lo q).ok
  have stream : Streams M d (patternLayout M q) :=
    Streams.of_AD ad ⟨patternNumber M q,(canonicalNumber_spec
      (fun c h => ((decodeShapeFamily_iff (lo q) (IU823FO.hi q) c).mp h).1)).1,(pattern_numbered q).1,(pattern_numbered q).2⟩
      (pattern_rich q)
  have ordR := lift_pattern_residual ad (dOrdPatternTarget (Num.const q) (V.root M)) (ordinal_pattern_residual ad ord q)
  let E (i : M.obj) := if read M ar i = (lo q).v then Misses M d (Lq i) else M.empty
  have eDef : V (base M) E := by
    unfold E
    apply V.ite (((V.const ar).rd (V.root M)).eq (V.const (lo q).v))
    · unfold Misses Lq
      apply vCut (V.const _)
      repeat' first | with_reducible apply vListAtPattern | s311
    · exact V.const _
  have eRes (i : M.obj) (hi : M.mem i I) : Residual M d M.empty (fun x => ¬ M.mem x (E i)) := by
    unfold E
    split
    · rename_i he
      exact complete_internal_finite_witness ad n stream (pattern_numbered q).1 (pattern_numbered q).2
        (pattern_genuine q) (listAtPattern_valid fam q i hi) (listAtPattern_matches he)
    · exact plain fun _ _ h => (M.empty_spec _ h).elim
  have witness := unite_intrinsic fam.1 (internal_Unite ad (pattern_numbered q).1 (pattern_numbered q).2)
    E eDef eRes
  have dW : D (base M) (fun x => ∀ i, M.mem i I → ¬ M.mem x (E i)) := by
    apply D.all
    have E' : V (base M).up (fun t => E t.2) := V.pull eDef (B:=(base M).up) (r:=fun t => t.2) (by
      intro f h
      rcases h with rfl|⟨p,rfl⟩
      · exact .inl rfl
      · exact (base M).up.param p)
    exact ((V.last (base M)).mem (V.const I)).imp (((V.root M).up.mem E').neg)
  have witnessW := lift_pattern_residual ad dW witness
  obtain ⟨F,_,readF⟩ := map_exists I (f:=Lq) (vListAtPattern (Num.const q) (V.root M))
  have avoid := unite_hits (I:=I) (F:=F) (q:=W) (d:=d) (k:=M.empty) fam.1 (internal_Unite ad (wide_pattern_numbered q).1 (wide_pattern_numbered q).2)
    (fun i hi => readF i hi ▸ listAtPattern_valid fam q i hi)
    sp.right ((sp.1 _).mpr (.inl ((singleton_iff _ _).mpr rfl))) (empty_not_pattern q)
    (full_FromSlices ad sp.right (wide_pattern_numbered q).1 (wide_pattern_numbered q).2)
    (fun p hp => full_fixed_omegaMeet ad sp.right hp (wide_pattern_numbered q).1 (wide_pattern_numbered q).2)
  refine ((ordR.and witnessW).and avoid).mono fun x hx h => ⟨h.1.1,?_,?_⟩
  · intro j hj same
    have fact := h.1.2 j hj
    unfold E at fact
    rw [ite_eq_left same] at fact
    have array := restrict_array sp.right hx.1
    apply Classical.byContradiction
    intro no
    apply fact
    rw [Misses,mem_cut _ (by cross311)]
    exact ⟨(mem_boards _ _).mpr array,no⟩
  · intro j hj
    have z := h.2 j hj
    rw [readF _ hj,BadHit,mem_cut _ (by cross311)] at z
    exact fun e => z ⟨(mem_boards _ _).mpr hx.1,e⟩

end IU311Internal

#print axioms IU311Internal.wide_pattern_residual
