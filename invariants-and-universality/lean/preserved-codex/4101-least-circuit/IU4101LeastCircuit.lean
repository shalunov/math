import IU4101StageCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomRecords IU4101BottomFiniteCode IU4101BottomCertificates IU4101WitnessedExtension
open IU4101RawNameCircuit IU4101StageCircuit IU4101DenseMixed Classical
noncomputable section
namespace IU4101LeastCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 13000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def oldGate (u : N M) := cp 0 u
def notStage (i w v : N M) := cp 1 (cp i (cp w v))
def leastGate (i w v : N M) := cp (t2 M) (cp i (cp w v))
def notLeast (i w v : N M) := cp (t3 M) (cp i (cp w v))
def traceGate (q : N M) := cp (t4 M) q

def Starts (q : N M) := 0 < lo q ∧ look q 0 = 0

def LeastAt (t : M.obj) (i w v : N M) :=
  M.mem (stageGate i w v).v t ∧ ∀ u : N M, u < v → ¬ M.mem (stageGate i w u).v t

def TraceAt (t : M.obj) (q : N M) :=
  Starts q ∧ ∀ i : N M, S i < lo q → LeastAt t i (look q i) (look q (S i))

def LiftEdges (E : M.obj) (g c : N M) :=
  let u := hi g
  let i := lo u
  let w := lo (hi u)
  let v := hi (hi u)
  (lo g = 0 ∧ lo c = 0 ∧ IU4102.val E u.v (hi c).v) ∨
  (lo g = 1 ∧ c = oldGate (stageGate i w v)) ∨
  (lo g = t2 M ∧ (c = notStage i w v ∨ ∃ a : N M, a < v ∧ c = oldGate (stageGate i w a))) ∨
  (lo g = t3 M ∧ c = leastGate i w v) ∨
  (lo g = t4 M ∧ ∃ a : N M, S a < lo u ∧ c = notLeast a (look u a) (look u (S a)))

def LiftInputs (L : M.obj) (g j : N M) :=
  (lo g = 0 ∧ IU4102.val L (hi g).v j.v) ∨
  (lo g = t4 M ∧ j = topWord M ∧ ¬ Starts (hi g))

def LiftTruth (t : M.obj) (g : N M) :=
  let u := hi g
  let i := lo u
  let w := lo (hi u)
  let v := hi (hi u)
  (lo g = 0 → M.mem u.v t) ∧
  (lo g = 1 → ¬ M.mem (stageGate i w v).v t) ∧
  (lo g = t2 M → LeastAt t i w v) ∧
  (lo g = t3 M → ¬ LeastAt t i w v) ∧
  (lo g = t4 M → TraceAt t u)

theorem stage_gate_code {i w v : Γ → N M} (di : Num A i) (dw : Num A w) (dv : Num A v) :
    Num A (fun t => stageGate (i t) (w t) (v t)) := (Num.const _).cp (di.cp (dw.cp dv))

theorem starts_code {q : Γ → N M} (dq : Num A q) : D A (fun t => Starts (q t)) :=
  ((Num.const 0).lt dq.lo).and ((dq.look (Num.const 0)).eq (Num.const 0))

theorem least_at_code {t : Γ → M.obj} {i w v : Γ → N M}
    (dt : V A t) (di : Num A i) (dw : Num A w) (dv : Num A v) :
    D A (fun a => LeastAt (t a) (i a) (w a) (v a)) := by
  apply D.and ((stage_gate_code di dw dv).v.mem dt)
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.lt dv.up).imp (((stage_gate_code di.up dw.up u).v.mem dt.up).neg)

theorem trace_at_code {t : Γ → M.obj} {q : Γ → N M} (dt : V A t) (dq : Num A q) :
    D A (fun a => TraceAt (t a) (q a)) := by
  apply D.and (starts_code dq)
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.s.lt dq.lo.up).imp (least_at_code dt.up u (dq.up.look u) (dq.up.look u.s))

theorem val_code {E : Γ → M.obj} {i j : Γ → N M} (dE : V A E) (di : Num A i) (dj : Num A j) :
    D A (fun t => IU4102.val (E t) (i t).v (j t).v) :=
  ((di.v.ord dj.v).mem dE).congr (fun _ => (val_iff _ _ _).symm)

theorem lift_edges_code (E : M.obj) {g c : Γ → N M} (dg : Num A g) (dc : Num A c) :
    D A (fun t => LiftEdges E (g t) (c t)) := by
  let u := dg.hi
  let i := u.lo
  let w := u.hi.lo
  let v := u.hi.hi
  apply D.or
  · exact (dg.lo.eq (Num.const 0)).and ((dc.lo.eq (Num.const 0)).and (val_code (V.const E) u dc.hi))
  apply D.or
  · exact (dg.lo.eq (Num.const 1)).and (dc.eq ((Num.const 0).cp (stage_gate_code i w v)))
  apply D.or
  · apply D.and (dg.lo.eq (Num.const _))
    apply D.or (dc.eq ((Num.const 1).cp (i.cp (w.cp v))))
    apply D.exN
    let a := Num.norm (V.last A)
    exact (a.lt v.up).and (dc.up.eq ((Num.const 0).cp (stage_gate_code i.up w.up a)))
  apply D.or
  · exact (dg.lo.eq (Num.const _)).and (dc.eq ((Num.const _).cp (i.cp (w.cp v))))
  apply D.and (dg.lo.eq (Num.const _))
  apply D.exN
  let a := Num.norm (V.last A)
  exact (a.s.lt u.lo.up).and (dc.up.eq ((Num.const _).cp (a.cp ((u.up.look a).cp (u.up.look a.s)))))

theorem lift_inputs_code (L : M.obj) {g j : Γ → N M} (dg : Num A g) (dj : Num A j) :
    D A (fun t => LiftInputs L (g t) (j t)) :=
  ((dg.lo.eq (Num.const 0)).and (val_code (V.const L) dg.hi dj)).or
    ((dg.lo.eq (Num.const _)).and ((dj.eq (Num.const _)).and (starts_code dg.hi).neg))

theorem lift_truth_code {t : Γ → M.obj} {g : Γ → N M} (dt : V A t) (dg : Num A g) :
    D A (fun a => LiftTruth (t a) (g a)) := by
  let u := dg.hi
  let i := u.lo
  let w := u.hi.lo
  let v := u.hi.hi
  apply D.and ((dg.lo.eq (Num.const 0)).imp (u.v.mem dt))
  apply D.and ((dg.lo.eq (Num.const 1)).imp (((stage_gate_code i w v).v.mem dt).neg))
  apply D.and ((dg.lo.eq (Num.const _)).imp (least_at_code dt i w v))
  apply D.and ((dg.lo.eq (Num.const _)).imp (least_at_code dt i w v).neg)
  exact (dg.lo.eq (Num.const _)).imp (trace_at_code dt u)

theorem lift_edges_down {E : M.obj} {g c : N M} (e : LiftEdges E g c) :
    lo c < lo g ∨ (lo g = 0 ∧ lo c = 0 ∧ IU4102.val E (hi g).v (hi c).v) := by
  obtain ⟨h01,h12,h23,h34,_,_⟩ := tag_seq M
  rcases e with r|⟨h,rfl⟩|⟨h,rfl|⟨a,av,rfl⟩⟩|⟨h,rfl⟩|⟨h,a,av,rfl⟩
  · exact .inr r
  · exact .inl (by simpa only [oldGate,lo_cp,h] using h01)
  · exact .inl (by simpa only [notStage,lo_cp,h] using h12)
  · exact .inl (by simpa only [oldGate,lo_cp,h] using IU823FO.trans h01 h12)
  · exact .inl (by simpa only [leastGate,lo_cp,h] using h23)
  · exact .inl (by simpa only [notLeast,lo_cp,h] using h34)

theorem lift_foundation {E E' : M.obj} (hE : IU4101.Founded M.omega E)
    (ee : ∀ i j : N M, IU4102.val E' i.v j.v ↔ LiftEdges E i j)
    (me : IU4101.Matrix M.omega E') : IU4101.Founded M.omega E' := by
  intro U subset nonempty
  let V₀ := IU311Internal.cut M M.omega (fun p => M.mem (oldGate (asN M p)).v U)
  have vd (i : N M) : M.mem i.v V₀ ↔ M.mem (oldGate i).v U := by
    unfold V₀ oldGate
    rw [IU311Internal.mem_cut _ (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U)),
      and_iff_right i.ok,asN_v]
  have vsub : M.sub V₀ M.omega := fun p h => ((IU311Internal.mem_cut _
    (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U)) p).mp h).1
  by_cases none : IU4102.void V₀
  · let Occ (l : N M) := ∃ n : N M, lo n = l ∧ M.mem n.v U
    have code : D (base M) (fun x => Occ (asN M x)) := by
      apply D.exN
      let n := Num.norm (V.last (base M))
      exact (n.lo.eq (Num.norm (V.root M)).up).and (n.v.mem (V.const U))
    obtain ⟨x,h⟩ := Classical.not_forall.mp nonempty
    have mem : M.mem x U := Classical.byContradiction h
    let i : N M := ⟨x,subset _ mem⟩
    obtain ⟨l,⟨a,ah,au⟩,minimal⟩ := IU823FO.Machine.least (P:=Occ) code ⟨lo i,i,rfl,mem⟩
    refine ⟨a.v,au,fun j v ju => ?_⟩
    let b : N M := ⟨j,subset _ ju⟩
    rcases lift_edges_down ((ee a b).mp v) with down|⟨a0,b0,_⟩
    · exact minimal (lo b) (ah ▸ down) ⟨b,rfl,ju⟩
    · have e : oldGate (hi a) = a := by unfold oldGate; rw [← a0,pair_split]
      exact none _ ((vd _).mpr (e.symm ▸ au))
  · obtain ⟨a,au,min⟩ := hE V₀ vsub none
    let n : N M := ⟨a,vsub _ au⟩
    refine ⟨(oldGate n).v,(vd n).mp au,fun j v ju => ?_⟩
    let b : N M := ⟨j,(IU4101.matrixType me v).2⟩
    rcases lift_edges_down ((ee (oldGate n) b).mp v) with down|⟨_,b0,l⟩
    · rw [oldGate,lo_cp] at down
      exact lt0 _ down
    · have e : oldGate (hi b) = b := by unfold oldGate; rw [← b0,pair_split]
      rw [oldGate,hi_cp] at l
      exact min _ l ((vd _).mpr (e.symm ▸ ju))

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem old_read (t : M.obj) (i : N M) : LiftTruth t (oldGate i) ↔ M.mem i.v t := by
  simp [LiftTruth,oldGate,t2,t3,t4,nz.symm]

theorem not_stage_read (t : M.obj) (i w v : N M) :
    LiftTruth t (notStage i w v) ↔ ¬ M.mem (stageGate i w v).v t := by
  simp [LiftTruth,notStage,t2,t3,t4]

theorem least_read (t : M.obj) (i w v : N M) : LiftTruth t (leastGate i w v) ↔ LeastAt t i w v := by
  simp [LiftTruth,leastGate,t2,t3,t4]

theorem not_least_read (t : M.obj) (i w v : N M) :
    LiftTruth t (notLeast i w v) ↔ ¬ LeastAt t i w v := by
  simp [LiftTruth,notLeast,t2,t3,t4]

theorem trace_read (t : M.obj) (q : N M) : LiftTruth t (traceGate q) ↔ TraceAt t q := by
  simp [LiftTruth,traceGate,t2,t3,t4]

def TestHit (L R x : M.obj) (g : N M) :=
  ∃ j : N M, LiftInputs L g j ∧ IU4102.row R j.v x

def EdgeHit (E t : M.obj) (g : N M) :=
  ∃ c : N M, LiftEdges E g c ∧ LiftTruth t c

theorem old_hits {E L R x t : M.obj} (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (i : N M) :
    (TestHit L R x (oldGate i) ↔ ∃ j, IU4102.val L i.v j ∧ IU4102.row R j x) ∧
    (EdgeHit E t (oldGate i) ↔ ∃ j, IU4102.val E i.v j ∧ M.mem j t) := by
  have test (j : N M) : LiftInputs L (oldGate i) j ↔ IU4102.val L i.v j.v := by
    simp [LiftInputs,oldGate,t2,t3,t4]
  have edge (j : N M) : LiftEdges E (oldGate i) j ↔ lo j = 0 ∧ IU4102.val E i.v (hi j).v := by
    simp [LiftEdges,oldGate,t2,t3,t4,nz.symm]
  constructor
  · constructor
    · rintro ⟨j,l,r⟩
      exact ⟨j.v,(test j).mp l,r⟩
    · rintro ⟨j,l,r⟩
      let a : N M := ⟨j,(IU4101.matrixType ml l).2⟩
      exact ⟨a,(test a).mpr l,r⟩
  · constructor
    · rintro ⟨j,e,r⟩
      have p := (edge j).mp e
      have eq : oldGate (hi j) = j := by unfold oldGate; rw [←p.1,pair_split]
      exact ⟨(hi j).v,p.2,(old_read _ _).mp (eq.symm ▸ r)⟩
    · rintro ⟨j,e,r⟩
      let a : N M := ⟨j,(IU4101.matrixType me e).2⟩
      refine ⟨oldGate a,(edge _).mpr ?_,(old_read _ _).mpr r⟩
      exact ⟨lo_cp _ _,(hi_cp _ _).symm ▸ e⟩

theorem least_children (E t : M.obj) (i w v : N M) :
    EdgeHit E t (leastGate i w v) ↔
      (¬ M.mem (stageGate i w v).v t) ∨ ∃ a : N M, a < v ∧ M.mem (stageGate i w a).v t := by
  have h (c : N M) : LiftEdges E (leastGate i w v) c ↔
      c = notStage i w v ∨ ∃ a : N M, a < v ∧ c = oldGate (stageGate i w a) := by
    simp [LiftEdges,leastGate,t2,t3,t4]
  constructor
  · rintro ⟨c,e,v⟩
    rcases (h _).mp e with rfl|⟨a,l,rfl⟩
    · exact .inl ((not_stage_read _ _ _ _).mp v)
    · exact .inr ⟨a,l,(old_read _ _).mp v⟩
  · rintro (e|⟨a,l,h'⟩)
    · exact ⟨_,(h _).mpr (.inl rfl),(not_stage_read _ _ _ _).mpr e⟩
    · exact ⟨_,(h _).mpr (.inr ⟨a,l,rfl⟩),(old_read _ _).mpr h'⟩

theorem trace_children (E t : M.obj) (q : N M) :
    EdgeHit E t (traceGate q) ↔ ∃ i : N M, S i < lo q ∧ ¬ LeastAt t i (look q i) (look q (S i)) := by
  have h (c : N M) : LiftEdges E (traceGate q) c ↔
      ∃ i : N M, S i < lo q ∧ c = notLeast i (look q i) (look q (S i)) := by
    simp [LiftEdges,traceGate,t2,t3,t4]
  constructor
  · rintro ⟨c,e,v⟩
    obtain ⟨i,l,rfl⟩ := (h _).mp e
    exact ⟨i,l,(not_least_read _ _ _ _).mp v⟩
  · rintro ⟨i,l,r⟩
    exact ⟨_,(h _).mpr ⟨i,l,rfl⟩,(not_least_read _ _ _ _).mpr r⟩

theorem trace_input (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R) (hx : M.mem x P.X)
    (L : M.obj) (q : N M) : TestHit L R x (traceGate q) ↔ ¬ Starts q := by
  have h (j : N M) : LiftInputs L (traceGate q) j ↔ j = topWord M ∧ ¬ Starts q := by
    simp [LiftInputs,traceGate,t2,t3,t4]
  constructor
  · rintro ⟨j,e,_⟩
    exact ((h j).mp e).2
  · intro e
    exact ⟨_,(h _).mpr ⟨rfl,e⟩,(top_word_rows P basis x).mpr hx⟩

theorem lift_semantics (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R) (hx : M.mem x P.X)
    {E L t : M.obj} (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (oldEval : IU4101.Eval M.omega R E L x t) (g : N M) :
    LiftTruth t g ↔ ¬ TestHit L R x g ∧ ¬ EdgeHit E t g := by
  by_cases h0 : lo g = 0
  · have e : oldGate (hi g) = g := by unfold oldGate; rw [←h0,pair_split]
    rw [← e,old_read]
    have h := old_hits (R:=R) (x:=x) (t:=t) me ml (hi g)
    rw [h.1,h.2]
    exact oldEval.2 _ (hi g).ok
  by_cases h1 : lo g = 1
  · have e : notStage (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold notStage
      rw [pair_split,pair_split,← h1,pair_split]
    rw [←e,not_stage_read]
    have ni : ¬ TestHit L R x (notStage (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
      rintro ⟨j,e,_⟩
      simp [LiftInputs,notStage,t2,t3,t4] at e
    have ed : EdgeHit E t (notStage (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) ↔
        M.mem (stageGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))).v t := by
      have h (c : N M) : LiftEdges E (notStage (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) c ↔
          c = oldGate (stageGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
        simp [LiftEdges,notStage,t2,t3,t4]
      constructor
      · rintro ⟨c,p,b⟩
        rw [(h c).mp p] at b
        exact (old_read _ _).mp b
      · intro b
        exact ⟨_,(h _).mpr rfl,(old_read _ _).mpr b⟩
    rw [and_iff_right ni,ed]
  by_cases h2 : lo g = t2 M
  · have e : leastGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold leastGate
      rw [pair_split,pair_split,← h2,pair_split]
    rw [←e,least_read,least_children]
    have ni : ¬ TestHit L R x (leastGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
      rintro ⟨j,e,_⟩
      simp [LiftInputs,leastGate,t2,t3,t4] at e
    rw [and_iff_right ni]
    exact ⟨fun ⟨h,m⟩ => fun bad => bad.elim (fun q => q h) (fun ⟨a,lt,l⟩ => m a lt l),
      fun e => ⟨Classical.byContradiction (fun h => e (.inl h)),fun a lt l => e (.inr ⟨a,lt,l⟩)⟩⟩
  by_cases h3 : lo g = t3 M
  · have e : notLeast (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold notLeast
      rw [pair_split,pair_split,← h3,pair_split]
    rw [←e,not_least_read]
    have ni : ¬ TestHit L R x (notLeast (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
      rintro ⟨j,e,_⟩
      simp [LiftInputs,notLeast,t2,t3,t4] at e
    have ed : EdgeHit E t (notLeast (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) ↔
        LeastAt t (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) := by
      have h (c : N M) : LiftEdges E (notLeast (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) c ↔
          c = leastGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) := by
        simp [LiftEdges,notLeast,t2,t3,t4]
      constructor
      · rintro ⟨c,p,b⟩
        rw [(h c).mp p] at b
        exact (least_read _ _ _ _).mp b
      · intro b
        exact ⟨_,(h _).mpr rfl,(least_read _ _ _ _).mpr b⟩
    rw [and_iff_right ni,ed]
  by_cases h4 : lo g = t4 M
  · have e : traceGate (hi g) = g := by unfold traceGate; rw [←h4,pair_split]
    rw [←e,trace_read,trace_input P basis hx,trace_children]
    exact ⟨fun ⟨h,q⟩ => ⟨fun e => e h,fun ⟨i,l,k⟩ => k (q i l)⟩,
      fun ⟨h,e⟩ => ⟨Classical.byContradiction h,
        fun i il => Classical.byContradiction (fun k => e ⟨i,il,k⟩)⟩⟩
  · have ni : ¬ TestHit L R x g := by
      rintro ⟨j,e,_⟩
      simp [LiftInputs,h0,h4] at e
    have ne : ¬ EdgeHit E t g := by
      rintro ⟨j,e,_⟩
      simp [LiftEdges,h0,h1,h2,h3,h4] at e
    simp [LiftTruth,h0,h1,h2,h3,h4,ni,ne]

/-- Retag the exact prior Boolean-stage circuit, and read every
    least successful extension and every finite run of those choices
    in one actual internally founded Borel circuit. -/
theorem actual_least_trace_circuit (P : RawPlan M) {C R z P₀ K : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (raw : IU311Internal.Raw M P₀ K) (Q : M.obj) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        (∀ i w v : N M, M.mem (leastGate i w v).v t ↔
          TraceP.Least (fun a => WitnessedStage P₀ z x Q i w a) v) ∧
        ∀ q : N M, M.mem (traceGate q).v t ↔ Starts q ∧
          ∀ i : N M, S i < lo q →
            TraceP.Least (fun a => WitnessedStage P₀ z x Q i (look q i) a) (look q (S i)) := by
  obtain ⟨EO,LO,me,ml,wf,ev⟩ := actual_finite_stage_circuit P basis za zv raw Q
  obtain ⟨E,mE,ee⟩ := IU4101Dictionary.actual_matrix (LiftEdges EO) (lift_edges_code EO)
  obtain ⟨L,mL,el⟩ := IU4101Dictionary.actual_matrix (LiftInputs LO) (lift_inputs_code LO)
  refine ⟨E,L,mE,mL,lift_foundation wf ee mE,fun x hx => ?_⟩
  obtain ⟨t,ev₀,stage⟩ := ev x hx
  obtain ⟨T,tt⟩ := sep M.omega (lift_truth_code (V.const t) (Num.norm (V.root M)))
  have tr (i : N M) : M.mem i.v T ↔ LiftTruth t i := by rw [tt,and_iff_right i.ok,asN_v]
  have least (i w v : N M) :
      LeastAt t i w v ↔ TraceP.Least (fun a => WitnessedStage P₀ z x Q i w a) v := by
    unfold LeastAt TraceP.Least
    exact and_congr (stage _ _ _) (forall_congr' fun a =>
      imp_congr_right fun _ => not_congr (stage _ _ _))
  refine ⟨T,⟨fun i h => ((tt i).mp h).1,fun i iw => ?_⟩,
    fun i w v => (tr _).trans ((least_read _ _ _ _).trans (least _ _ _)),fun q => ?_⟩
  · let n : N M := ⟨i,iw⟩
    have tests : (∃ j, IU4102.val L i j ∧ IU4102.row R j x) ↔ TestHit LO R x n := by
      constructor
      · rintro ⟨j,l,r⟩
        let a : N M := ⟨j,(IU4101.matrixType mL l).2⟩
        exact ⟨a,(el n a).mp l,r⟩
      · rintro ⟨a,l,r⟩
        exact ⟨a.v,(el n a).mpr l,r⟩
    have edges : (∃ j, IU4102.val E i j ∧ M.mem j T) ↔ EdgeHit EO t n := by
      constructor
      · rintro ⟨j,l,r⟩
        let a : N M := ⟨j,(IU4101.matrixType mE l).2⟩
        exact ⟨a,(ee n a).mp l,(tr a).mp r⟩
      · rintro ⟨a,l,r⟩
        exact ⟨a.v,(ee n a).mpr l,(tr a).mpr r⟩
    change M.mem n.v T ↔ _
    exact (tr n).trans ((lift_semantics P basis hx me ml ev₀ n).trans
      (and_congr (not_congr tests.symm) (not_congr edges.symm)))
  · exact (tr _).trans ((trace_read t q).trans (and_congr Iff.rfl
      (forall_congr' fun i => imp_congr_right fun _ => least _ _ _)))


open IU4101AnchoredBoard IU4101BottomExtension IU4101BottomCoverage

def chooseWitness (P z X Q : M.obj) (i w : N M) :=
  pick 0 (TraceP.Least (fun v => WitnessedStage P z X Q i w v))

theorem choose_witness_code {P z X Q : Γ → M.obj} {i w : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q) (di : Num A i) (dw : Num A w) :
    Num A (fun t => chooseWitness (P t) (z t) (X t) (Q t) (i t) (w t)) := by
  unfold chooseWitness TraceP.Least
  apply Num.pick
  let v := Num.norm (V.last A)
  apply D.and (witnessed_stage_code dP.up dz.up dX.up dQ.up di.up dw.up v)
  apply D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt v.up).imp (witnessed_stage_code dP.up.up dz.up.up dX.up.up dQ.up.up di.up.up dw.up.up j).neg

theorem chosen_witness {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (h : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w)) (i : N M) :
    TraceP.Least (fun v => WitnessedStage P z X Q i w v) (chooseWitness P z X Q i w) := by
  obtain ⟨v,p⟩ := TraceP.least_exists (witnessed_stage_code (V.const P) (V.const z) (V.const X) (V.const Q)
    (Num.const i) (Num.const w) (Num.norm (V.root M))) (witnessed_stage_exists raw tests good h i)
  have e : chooseWitness P z X Q i w = v :=
    pick_spec p fun _ p' => anti (TraceP.Least.le p' p.1) (TraceP.Least.le p p'.1)
  rw [e]
  exact p

def witnessedPlan (P z X Q : M.obj) := iter 0 (chooseWitness P z X Q)

theorem witnessed_plan_inside (P z X Q : M.obj) : Inside (witnessedPlan P z X Q) :=
  graph_exists (Num.iter (s:=fun _ => chooseWitness P z X Q) (Num.const 0) (Num.norm (V.root M))
    (choose_witness_code (V.const P) (V.const z) (V.const X) (V.const Q)
      (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up))))

theorem witnessed_plan_code {P z X Q : Γ → M.obj} (dP : V A P) (dz : V A z)
    (dX : V A X) (dQ : V A Q) : FnV A (fun t => witnessedPlan (P t) (z t) (X t) (Q t)) := by
  change Num A.up (fun t => witnessedPlan (P t.1) (z t.1) (X t.1) (Q t.1) (asN M t.2))
  exact Num.iter (s:=fun (t : Γ × M.obj) => chooseWitness (P t.1) (z t.1) (X t.1) (Q t.1))
    (Num.const 0) (Num.norm (V.last A)) (choose_witness_code dP.up.up.up dz.up.up.up dX.up.up.up dQ.up.up.up
      (Num.norm (V.last A.up)).up (Num.norm (V.last A.up.up)))

theorem witnessed_plan_zero (P z X Q : M.obj) : witnessedPlan P z X Q 0 = 0 := by
  unfold witnessedPlan
  exact iter_zero _ (fun i w => choose_witness_code (V.const P) (V.const z) (V.const X)
    (V.const Q) i w)

theorem witnessed_plan_succ (P z X Q : M.obj) (n : N M) :
    witnessedPlan P z X Q (S n) = chooseWitness P z X Q n (witnessedPlan P z X Q n) := by
  unfold witnessedPlan
  exact iter_succ _ (fun i w => choose_witness_code (V.const P) (V.const z) (V.const X)
    (V.const Q) i w) n

theorem witnessed_plan_actual {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) :
    (∀ n, RecordMark P z X (tailDomain M) (slotSet (witnessedPlan P z X Q n))
      (markOf P z X (witnessedPlan P z X Q n))) ∧
    ∀ n, TraceP.Least (fun a => WitnessedStage P z X Q n (witnessedPlan P z X Q n) a)
      (witnessedPlan P z X Q (S n)) := by
  have legal (n : N M) : RecordMark P z X (tailDomain M) (slotSet (witnessedPlan P z X Q n))
      (markOf P z X (witnessedPlan P z X Q n)) := by
    apply D.ind (r:=fun i => RecordMark P z X (tailDomain M) (slotSet (witnessedPlan P z X Q i))
      (markOf P z X (witnessedPlan P z X Q i))) _ _ _ n
    · let i := Num.norm (V.root M)
      let w := (witnessed_plan_code (V.const P) (V.const z) (V.const X) (V.const Q)).call i
      exact record_mark_code (V.const P) (V.const z) (V.const X) (V.const _) (slot_set_code w)
        (mark_of_code (V.const P) (V.const z) (V.const X) w)
    · rw [witnessed_plan_zero,zero_slots,zero_mark]
      exact empty_mark P z X (tailDomain M)
    · intro i q
      rw [witnessed_plan_succ]
      exact (chosen_witness raw tests good q i).1.1
  exact ⟨legal,fun n => (witnessed_plan_succ P z X Q n).symm ▸ chosen_witness raw tests good (legal n) n⟩

def WitnessTrace (P z X Q : M.obj) (q : N M) :=
  Starts q ∧ ∀ i : N M, S i < lo q →
    TraceP.Least (fun a => WitnessedStage P z X Q i (look q i) a) (look q (S i))

theorem trace_word_exists {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) (n : N M) :
    ∃ q : N M, lo q = S n ∧ WitnessTrace P z X Q q := by
  let f := witnessedPlan P z X Q
  let q := tab (S n) f
  have df := witnessed_plan_inside P z X Q
  have len : lo q = S n := lo_tab _ _
  have h₀ : (0 : N M) < S n := by
    apply ltS.mpr
    exact (total _ _).resolve_right fun h => lt0 _ h
  refine ⟨q,len,⟨len.symm ▸ h₀,?_⟩,fun i iS => ?_⟩
  · rw [look_tab df h₀]
    exact witnessed_plan_zero _ _ _ _
  · have hi : S i < S n := len ▸ iS
    rw [look_tab df (IU823FO.trans (next _) hi),look_tab df hi]
    exact (witnessed_plan_actual raw tests good).2 i

theorem trace_word_exact {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {q : N M}
    (h : WitnessTrace P z X Q q) (n : N M) (hn : n < lo q) :
    look q n = witnessedPlan P z X Q n := by
  have a := (witnessed_plan_actual (z:=z) (X:=X) raw tests good).2
  apply D.ind (r:=fun n => n < lo q → look q n = witnessedPlan P z X Q n) _ _ _ n hn
  · let i := Num.norm (V.root M)
    let w := (witnessed_plan_code (V.const P) (V.const z) (V.const X) (V.const Q)).call i
    exact (i.lt (Num.const (lo q))).imp (((Num.const q).look i).eq w)
  · intro _
    rw [witnessed_plan_zero]
    exact h.1.2
  · intro i ih il
    have b := h.2 i il
    rw [ih (IU823FO.trans (next _) il)] at b
    exact anti (TraceP.Least.le b (a i).1) (TraceP.Least.le (a i) b.1)

end IU4101LeastCircuit
