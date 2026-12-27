import IU4101MaskEqualityCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawNameCircuit IU4101FirstSuccessorAlphabet IU4101BottomRecords IU4101DenseMixed
open IU4101CircuitExtension IU4101MaskEqualityCircuit Classical
open IU4101SuccessorCircuit (t2 t3 t4)
noncomputable section
namespace IU4101SymbolEqualityCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def markerEq (i j : N M) := cp 1 (cp i j)
def notMarker (i j : N M) := cp (t2 M) (cp i j)
def notMask (i j : N M) := cp (t3 M) (cp i j)
def symbolEq (i j : N M) := cp (t4 M) (cp i j)

def kind (i : N M) := if i = 0 then 0 else if lo (pred i) = 0 then 1 else t2 M
def arg (i : N M) := hi (pred i)
def crossesZero (i j : N M) := (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)

def NewEdges (g d : N M) :=
  let i := lo (hi g)
  let j := hi (hi g)
  (lo g = t2 M ∧ d = markerEq i j) ∨
  (lo g = t3 M ∧ d = old (equalAt i j)) ∨
  (lo g = t4 M ∧
    (kind i = 1 ∧ kind j = 1 ∧ d = notMarker (arg i) (arg j) ∨
     kind i = t2 M ∧ kind j = t2 M ∧ d = notMask (arg i) (arg j)))

def NewInputs (L : M.obj) (g b : N M) :=
  let i := lo (hi g)
  let j := hi (hi g)
  (lo g = 1 ∧
    (i ≠ 0 ∧ j ≠ 0 ∧ IU4102.val L (cp (pred i) (pred j)).v b.v ∨ crossesZero i j ∧ b = topWord M)) ∨
  (lo g = t4 M ∧ kind i ≠ kind j ∧ b = topWord M)

def MSet (z s x : M.obj) (i : N M) := selectedLetterSet z x (read M (read M x s) i.v)

def NewTruth (z s x : M.obj) (_ : M.obj) (g : N M) :=
  let i := lo (hi g)
  let j := hi (hi g)
  (lo g = 1 → (nameAt z x i).v = (nameAt z x j).v) ∧
  (lo g = t2 M → (nameAt z x i).v ≠ (nameAt z x j).v) ∧
  (lo g = t3 M → MSet z s x i ≠ MSet z s x j) ∧
  (lo g = t4 M → symbolAt z s x i = symbolAt z s x j)

theorem kind_code {i : Γ → N M} (di : Num A i) : Num A (fun t => kind (i t)) :=
  Num.cond (di.eq (Num.const 0)) (Num.const 0)
    (Num.cond (di.pred.lo.eq (Num.const 0)) (Num.const 1) (Num.const (t2 M)))

theorem crosses_code {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    IU823FO.D A (fun t => crossesZero (i t) (j t)) :=
  let a := di.eq (Num.const 0)
  let b := dj.eq (Num.const 0)
  (a.and b.neg).or (a.neg.and b)

private theorem num_val (E : M.obj) {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun r => IU4102.val E (a r).v (b r).v) :=
  ((da.v.ord db.v).mem (V.const E)).congr (fun _ => (val_iff _ _ _).symm)

theorem new_edges_code : NumRel (M:=M) NewEdges := by
  intro Γ A g d dg dd
  let i := dg.hi.lo
  let j := dg.hi.hi
  let ki := kind_code i
  let kj := kind_code j
  let addr := i.pred.hi.cp j.pred.hi
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const (t2 M))).and (dd.eq ((Num.const 1).cp (i.cp j)))
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const (t3 M))).and
      (dd.eq ((Num.const 0).cp ((Num.const (t3 M)).cp (i.cp j))))
  exact (dg.lo.eq (Num.const (t4 M))).and
    (((ki.eq (Num.const 1)).and ((kj.eq (Num.const 1)).and
      (dd.eq ((Num.const (t2 M)).cp addr)))).or
     ((ki.eq (Num.const (t2 M))).and ((kj.eq (Num.const (t2 M))).and
      (dd.eq ((Num.const (t3 M)).cp addr)))))

theorem new_inputs_code (L : M.obj) : NumRel (NewInputs L) := by
  intro Γ A g b dg db
  let i := dg.hi.lo
  let j := dg.hi.hi
  let ni := (i.eq (Num.const 0)).neg
  let nj := (j.eq (Num.const 0)).neg
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const 1)).and
      ((ni.and (nj.and (num_val L (i.pred.cp j.pred) db))).or
       ((crosses_code i j).and (db.eq (Num.const (topWord M)))))
  exact (dg.lo.eq (Num.const (t4 M))).and
    (((kind_code i).eq (kind_code j)).neg.and (db.eq (Num.const (topWord M))))

theorem new_truth_code (z s x : M.obj) : TruthRel (NewTruth z s x) := by
  intro Γ A t g _ dg
  let i := dg.hi.lo
  let j := dg.hi.hi
  let zi := V.const (A:=A) z
  let si := V.const (A:=A) s
  let xi := V.const (A:=A) x
  let names := ((name_at_code zi xi i).v.eq (name_at_code zi xi j).v)
  let sets := ((selected_letter_set_code zi xi ((xi.rd si).rd i.v)).eq
    (selected_letter_set_code zi xi ((xi.rd si).rd j.v)))
  exact ((dg.lo.eq (Num.const 1)).imp names).and
    (((dg.lo.eq (Num.const (t2 M))).imp names.neg).and
     (((dg.lo.eq (Num.const (t3 M))).imp sets.neg).and
      ((dg.lo.eq (Num.const (t4 M))).imp ((symbol_at_code zi si xi i).eq (symbol_at_code zi si xi j)))))

theorem edges_down (g d : N M) (h : NewEdges g d) : lo d < lo g := by
  have e1 : (1 : N M) < t2 M := next _
  have e2 : t2 M < t3 M := next _
  have e3 : t3 M < t4 M := next _
  have e03 := IU823FO.trans (next (0 : N M)) (IU823FO.trans e1 e2)
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩
  · simpa only [markerEq,lo_cp,h] using e1
  · simpa only [old,lo_cp,h] using e03
  · simpa only [notMarker,lo_cp,h] using IU823FO.trans e2 e3
  · simpa only [notMask,lo_cp,h] using e3

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem marker_read (z s x t : M.obj) (i j : N M) :
    Truth (NewTruth z s x) t (markerEq i j) ↔ (nameAt z x i).v = (nameAt z x j).v := by
  simp [Truth,NewTruth,markerEq,t2,t3,t4]

theorem not_marker_read (z s x t : M.obj) (i j : N M) :
    Truth (NewTruth z s x) t (notMarker i j) ↔ (nameAt z x i).v ≠ (nameAt z x j).v := by
  simp [Truth,NewTruth,notMarker,t2,t3,t4]

theorem not_mask_read (z s x t : M.obj) (i j : N M) :
    Truth (NewTruth z s x) t (notMask i j) ↔ MSet z s x i ≠ MSet z s x j := by
  simp [Truth,NewTruth,notMask,t2,t3,t4]

theorem symbol_read (z s x t : M.obj) (i j : N M) :
    Truth (NewTruth z s x) t (symbolEq i j) ↔ symbolAt z s x i = symbolAt z s x j := by
  simp [Truth,NewTruth,symbolEq,t2,t3,t4]

private theorem kind_cases (i : N M) : kind i = 0 ∨ kind i = 1 ∨ kind i = t2 M := by
  unfold kind
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

private theorem symbol_repr (z s x : M.obj) (i : N M) :
    symbolAt z s x i = M.ordered (kind i).v
      (if kind i = 0 then M.empty else
        if kind i = 1 then (nameAt z x (arg i)).v else MSet z s x (arg i)) := by
  unfold symbolAt kind arg MSet
  by_cases h : i = 0
  · simp [h,dummySymbol]
  · by_cases e : lo (pred i) = 0
    · simp [h,e,markerSymbol]
    · simp [h,e,actualSymbol,t2]

theorem symbol_eq_exact (z s x : M.obj) (i j : N M) :
    symbolAt z s x i = symbolAt z s x j ↔ kind i = kind j ∧
      (kind i = 1 → (nameAt z x (arg i)).v = (nameAt z x (arg j)).v) ∧
      (kind i = t2 M → MSet z s x (arg i) = MSet z s x (arg j)) := by
  rw [symbol_repr,symbol_repr]
  constructor
  · intro e
    have h := N.ext (op_inj e).1
    have he := (op_inj e).2
    refine ⟨h,fun t => ?_,fun t => ?_⟩
    · simpa [t,h.symm.trans t] using he
    · simpa [t,h.symm.trans t,t2] using he
  · rintro ⟨h,e,f⟩
    rw [←h]
    rcases kind_cases i with k|k|k
    · simp [k]
    · simp [k,e k]
    · simp [k,f k,t2]

private theorem chosen_eval {E L E' L' R x t : M.obj} {F I : N M → N M → Prop}
    {New : M.obj → N M → Prop} (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (e' : IU4101.Matrix M.omega E') (l' : IU4101.Matrix M.omega L')
    (er : ∀ i j : N M, IU4102.val E' i.v j.v ↔ Edges E F i j)
    (lr : ∀ i j : N M, IU4102.val L' i.v j.v ↔ Inputs L I i j)
    (ncode : TruthRel New)
    (ev : IU4101.Eval M.omega R E L x t)
    (h : ∀ g : N M, lo g ≠ 0 →
      (New t g ↔ ¬ TestHit L R x I g ∧ ¬ EdgeHit E t F New g)) :
    ∃ t', IU4101.Eval M.omega R E' L' x t' ∧
      ∀ g : N M, M.mem g.v t' ↔ Truth New t g := by
  obtain ⟨t',tt⟩ := sep M.omega (truth_code ncode (V.const t) (Num.norm (V.root M)))
  have reads (g : N M) : M.mem g.v t' ↔ Truth New t g := by rw [tt,and_iff_right g.ok,asN_v]
  refine ⟨t',⟨fun i ih => ((tt i).mp ih).1,fun z zo => ?_⟩,reads⟩
  let g : N M := ⟨z,zo⟩
  have te : TestHit L R x I g ↔ ∃ j, IU4102.val L' z j ∧ IU4102.row R j x := by
    constructor
    · rintro ⟨j,a,b⟩
      exact ⟨j.v,(lr g j).mpr a,b⟩
    · rintro ⟨j,a,b⟩
      let i : N M := ⟨j,(IU4101.matrixType l' a).2⟩
      exact ⟨i,(lr g i).mp a,b⟩
  have ee : EdgeHit E t F New g ↔ ∃ j, IU4102.val E' z j ∧ M.mem j t' := by
    constructor
    · rintro ⟨j,a,b⟩
      exact ⟨j.v,(er g j).mpr a,(reads j).mpr b⟩
    · rintro ⟨j,a,b⟩
      let i : N M := ⟨j,(IU4101.matrixType e' a).2⟩
      exact ⟨i,(er g i).mp a,(reads i).mp b⟩
  have out : Truth New t g ↔ ¬ TestHit L R x I g ∧ ¬ EdgeHit E t F New g := by
    by_cases g0 : lo g = 0
    · have eq : old (hi g) = g := by unfold old; rw [←g0,pair_split]
      have inp (j : N M) : Inputs L I g j ↔ IU4102.val L (hi g).v j.v := by simp [Inputs,g0]
      have edg (j : N M) : Edges E F g j ↔ lo j = 0 ∧ IU4102.val E (hi g).v (hi j).v := by
        simp [Edges,g0]
      have it : TestHit L R x I g ↔ ∃ j, IU4102.val L (hi g).v j ∧ IU4102.row R j x := by
        constructor
        · rintro ⟨j,l,a⟩
          exact ⟨j.v,(inp j).mp l,a⟩
        · rintro ⟨j,l,a⟩
          let y : N M := ⟨j,(IU4101.matrixType ml l).2⟩
          exact ⟨y,(inp y).mpr l,a⟩
      have et : EdgeHit E t F New g ↔ ∃ j, IU4102.val E (hi g).v j ∧ M.mem j t := by
        constructor
        · rintro ⟨j,l,a⟩
          obtain ⟨j0,e⟩ := (edg j).mp l
          have p : old (hi j) = j := by unfold old; rw [←j0,pair_split]
          exact ⟨(hi j).v,e,(old_read New t _).mp (p.symm ▸ a)⟩
        · rintro ⟨j,a,b⟩
          let y : N M := ⟨j,(IU4101.matrixType me a).2⟩
          exact ⟨old y,(edg _).mpr ⟨lo_cp _ _,(hi_cp _ _).symm ▸ a⟩,(old_read New t _).mpr b⟩
      have zt : Truth New t g ↔ M.mem (hi g).v t := by
        rw [←eq,old_read,old,hi_cp]
      rw [zt,it,et]
      exact ev.2 _ (hi g).ok
    · exact (active_read New t g0).trans (h g g0)
  exact (reads g).trans (out.trans (and_congr (not_congr te) (not_congr ee)))

private theorem raw_inputs_exact {L R z x t : M.obj}
    (ml : IU4101.Matrix M.omega L) (ev : IU4101.Eval M.omega R M.empty L x t)
    (eq : ∀ i j : N M, M.mem (cp i j).v t ↔ rawName z x i = rawName z x j)
    (i j : N M) :
    (¬ ∃ b : N M, IU4102.val L (cp i j).v b.v ∧ IU4102.row R b.v x) ↔
      rawName z x i = rawName z x j := by
  have equiv : (∃ b : N M, IU4102.val L (cp i j).v b.v ∧ IU4102.row R b.v x) ↔
      ∃ b, IU4102.val L (cp i j).v b ∧ IU4102.row R b x := by
    constructor
    · rintro ⟨b,h,y⟩
      exact ⟨b.v,h,y⟩
    · rintro ⟨b,h,y⟩
      exact ⟨⟨b,(IU4101.matrixType ml h).2⟩,h,y⟩
  have empty : ¬ ∃ b, IU4102.val M.empty (cp i j).v b ∧ M.mem b t := by
    rintro ⟨b,h,_⟩
    exact M.empty_spec _ ((val_iff _ _ _).mp h)
  exact (not_congr equiv).trans (((ev.2 _ (cp i j).ok).trans (and_iff_left empty)).symm.trans (eq i j))

private theorem active_semantics (P : RawPlan M) {C R z s x E Lmask Lraw t tr : M.obj}
    (basis : Refined P C R) (xx : M.mem x P.X)
    (ml : IU4101.Matrix M.omega Lraw) (rawEval : IU4101.Eval M.omega R M.empty Lraw x tr)
    (rawExact : ∀ i j : N M, M.mem (cp i j).v tr ↔ rawName z x i = rawName z x j)
    (maskExact : ∀ i j : N M, M.mem (equalAt i j).v t ↔ MSet z s x i = MSet z s x j)
    (g : N M) (g0 : lo g ≠ 0) :
    NewTruth z s x t g ↔ ¬ TestHit Lmask R x (NewInputs Lraw) g ∧ ¬ EdgeHit E t NewEdges (NewTruth z s x) g := by
  let i := lo (hi g)
  let j := hi (hi g)
  have ed (b : N M) : Edges E NewEdges g b ↔ NewEdges g b := by simp [Edges,g0]
  have inp (b : N M) : Inputs Lmask (NewInputs Lraw) g b ↔ NewInputs Lraw g b := by simp [Inputs,g0]
  have top : IU4102.row R (topWord M).v x := (top_word_rows P basis _).mpr xx
  by_cases h1 : lo g = 1
  · have htr : NewTruth z s x t g ↔ (nameAt z x i).v = (nameAt z x j).v := by
      simp [NewTruth,i,j,h1,t2,t3,t4]
    have no : ¬ EdgeHit E t NewEdges (NewTruth z s x) g := by
      rintro ⟨b,a,_⟩
      have e := (ed b).mp a
      simp [NewEdges,h1,t2,t3,t4] at e
    have its : TestHit Lmask R x (NewInputs Lraw) g ↔
        (i ≠ 0 ∧ j ≠ 0 ∧ ∃ b : N M, IU4102.val Lraw (cp (pred i) (pred j)).v b.v ∧ IU4102.row R b.v x) ∨
          crossesZero i j := by
      constructor
      · rintro ⟨b,v,r⟩
        have this := (inp b).mp v
        unfold NewInputs at this
        simp [h1,t2,t3,t4] at this
        rcases this with ⟨li,lj,w⟩|⟨a,_⟩
        · exact .inl ⟨li,lj,b,w,r⟩
        · exact .inr a
      · rintro (⟨li,lj,b,va,r⟩|a)
        · exact ⟨b,(inp b).mpr (.inl ⟨h1,.inl ⟨li,lj,va⟩⟩),r⟩
        · exact ⟨_,(inp _).mpr (.inl ⟨h1,.inr ⟨a,rfl⟩⟩),top⟩
    rw [and_iff_left no,its,htr,name_at_compare]
    by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp [a,b,crossesZero,raw_inputs_exact ml rawEval rawExact]
  by_cases h2 : lo g = t2 M
  · have htr : NewTruth z s x t g ↔ (nameAt z x i).v ≠ (nameAt z x j).v := by
      simp [NewTruth,i,j,h2,t2,t3,t4]
    have ni : ¬ TestHit Lmask R x (NewInputs Lraw) g := by
      rintro ⟨b,v,_⟩
      have h := (inp b).mp v
      simp [NewInputs,h2,t2,t3,t4] at h
    have eds : EdgeHit E t NewEdges (NewTruth z s x) g ↔ (nameAt z x i).v = (nameAt z x j).v := by
      constructor
      · rintro ⟨b,a,r⟩
        have p := (ed b).mp a
        have e : b = markerEq i j := by simpa [NewEdges,i,j,h2,t2,t3,t4] using p
        exact (marker_read _ _ _ _ _ _).mp (e ▸ r)
      · intro p
        exact ⟨_,(ed _).mpr (.inl ⟨h2,rfl⟩),(marker_read _ _ _ _ _ _).mpr p⟩
    rw [and_iff_right ni,eds,htr]
  by_cases h3 : lo g = t3 M
  · have htr : NewTruth z s x t g ↔ MSet z s x i ≠ MSet z s x j := by
      simp [NewTruth,i,j,h3,t2,t3,t4]
    have ni : ¬ TestHit Lmask R x (NewInputs Lraw) g := by
      rintro ⟨b,v,_⟩
      have h := (inp b).mp v
      simp [NewInputs,h3,t2,t3,t4] at h
    have eds : EdgeHit E t NewEdges (NewTruth z s x) g ↔ MSet z s x i = MSet z s x j := by
      constructor
      · rintro ⟨b,a,r⟩
        have p := (ed b).mp a
        have e : b = old (equalAt i j) := by simpa [NewEdges,i,j,h3,t2,t3,t4] using p
        exact (maskExact i j).mp ((old_read _ _ _).mp (e ▸ r))
      · intro p
        exact ⟨_,(ed _).mpr (.inr (.inl ⟨h3,rfl⟩)),(old_read _ _ _).mpr ((maskExact i j).mpr p)⟩
    rw [and_iff_right ni,eds,htr]
  by_cases h4 : lo g = t4 M
  · have htr : NewTruth z s x t g ↔ symbolAt z s x i = symbolAt z s x j := by
      simp [NewTruth,i,j,h4,t2,t3,t4]
    have ins : TestHit Lmask R x (NewInputs Lraw) g ↔ kind i ≠ kind j := by
      constructor
      · rintro ⟨b,a,_⟩
        have p := (inp b).mp a
        simp [NewInputs,h4,t2,t3,t4] at p
        exact p.1
      · intro h
        exact ⟨_,(inp _).mpr (.inr ⟨h4,h,rfl⟩),top⟩
    have eds : EdgeHit E t NewEdges (NewTruth z s x) g ↔
        (kind i = 1 ∧ kind j = 1 ∧ (nameAt z x (arg i)).v ≠ (nameAt z x (arg j)).v) ∨
        (kind i = t2 M ∧ kind j = t2 M ∧ MSet z s x (arg i) ≠ MSet z s x (arg j)) := by
      constructor
      · rintro ⟨b,a,r⟩
        have p := (ed b).mp a
        have e :
            (kind i = 1 ∧ kind j = 1 ∧ b = notMarker (arg i) (arg j)) ∨
            (kind i = t2 M ∧ kind j = t2 M ∧ b = notMask (arg i) (arg j)) := by
          simpa [NewEdges,i,j,h4,t2,t3,t4] using p
        rcases e with ⟨ki,kj,rfl⟩|⟨ki,kj,rfl⟩
        · exact .inl ⟨ki,kj,(not_marker_read _ _ _ _ _ _).mp r⟩
        · exact .inr ⟨ki,kj,(not_mask_read _ _ _ _ _ _).mp r⟩
      · rintro (⟨ki,kj,ne⟩|⟨ki,kj,ne⟩)
        · exact ⟨_,(ed _).mpr (.inr (.inr ⟨h4,.inl ⟨ki,kj,rfl⟩⟩)),
            (not_marker_read _ _ _ _ _ _).mpr ne⟩
        · exact ⟨_,(ed _).mpr (.inr (.inr ⟨h4,.inr ⟨ki,kj,rfl⟩⟩)),
            (not_mask_read _ _ _ _ _ _).mpr ne⟩
    rw [ins,eds,htr,symbol_eq_exact]
    constructor
    · rintro ⟨h,a,b⟩
      exact ⟨fun ne => ne h,fun e => e.elim (fun p => p.2.2 (a p.1)) (fun p => p.2.2 (b p.1))⟩
    · rintro ⟨h,r⟩
      have e := Classical.byContradiction h
      exact ⟨e,fun k => Classical.byContradiction (fun ne => r (.inl ⟨k,e.symm.trans k,ne⟩)),
        fun k => Classical.byContradiction (fun ne => r (.inr ⟨k,e.symm.trans k,ne⟩))⟩
  · simp [NewTruth,h1,h2,h3,h4]
    constructor
    · rintro ⟨b,l,_⟩
      have a := (inp b).mp l
      simp [NewInputs,h1,h4] at a
    · rintro ⟨b,l,_⟩
      have a := (ed b).mp l
      simp [NewEdges,h2,h3,h4] at a

/-- One model-founded Borel circuit decides literal equality of all
    semantic first-successor symbols, including dummy, markers with
    repeated names, and selected-family symbols with repeated masks. -/
theorem actual_symbol_equality_circuit (P : RawPlan M) {C R z s : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (sa : M.mem s P.a) (one : IU4102.succ z s) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        ∀ i j : N M, M.mem (symbolEq i j).v t ↔ symbolAt z s x i = symbolAt z s x j := by
  obtain ⟨E,Lmask,me,ml,well,maskEval⟩ := actual_selected_mask_equality_circuit P basis za zv sa one
  obtain ⟨Lraw,mr,_,rawEval⟩ := actual_raw_name_equality_circuit P basis za zv
  obtain ⟨E',e',er⟩ := IU4101Dictionary.actual_matrix (Edges E NewEdges) (edges_code E new_edges_code)
  obtain ⟨L',l',lr⟩ := IU4101Dictionary.actual_matrix (Inputs Lmask (NewInputs Lraw))
    (inputs_code Lmask (new_inputs_code Lraw))
  refine ⟨E',L',e',l',foundation well edges_down er e',fun x hx => ?_⟩
  obtain ⟨t,ev,rm⟩ := maskEval x hx
  obtain ⟨r,rv,rr⟩ := rawEval x hx
  obtain ⟨t',ev',read⟩ := chosen_eval me ml e' l' er lr (new_truth_code z s x) ev
    (active_semantics P basis hx mr rv rr rm)
  exact ⟨t',ev',fun i j => (read _).trans (symbol_read z s x t i j)⟩


end IU4101SymbolEqualityCircuit
