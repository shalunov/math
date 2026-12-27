import IU4101FirstSuccessorObservation

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101BottomBoard IU4101BottomRecords IU4101BottomWords IU4101FiniteBasis IU4101SignedBasis
open IU4101FirstSuccessorObservation IU4101RawNameCircuit IU4101DenseMixed IU4102.Native Classical
noncomputable section
namespace IU4101SuccessorCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def t2 (M : Model.{u}) := S (1 : N M)
def t3 (M : Model.{u}) := S (t2 M)
def t4 (M : Model.{u}) := S (t3 M)
def t5 (M : Model.{u}) := S (t4 M)

def equ (i j : N M) := cp 0 (cp i j)
def different (i j : N M) := cp 1 (cp i j)
def absent (i k : N M) := cp (t2 M) (cp i k)
def witness (i j k : N M) := cp (t3 M) (cp i (cp j k))
def noneFound (i j : N M) := cp (t4 M) (cp i j)
def found (i j : N M) := cp (t5 M) (cp i j)

def Edges (g d : N M) :=
  (lo g = 1 ∧ d = cp 0 (hi g)) ∨
  (lo g = t3 M ∧
    (d = different (pred (lo (hi (hi g)))) (hi (hi (hi g))) ∨
     d = absent (lo (hi g)) (hi (hi (hi g))))) ∨
  (lo g = t4 M ∧ hi (hi g) ≠ 0 ∧ ∃ k : N M,
    d = witness (lo (hi g)) (hi (hi g)) k) ∨
  (lo g = t5 M ∧ d = cp (t4 M) (hi g))

def Inputs (P : RawPlan M) (z s : M.obj) (g b : N M) :=
  (lo g = 0 ∧ readsViolation P z (hi g) b) ∨
  (lo g = t2 M ∧
    b = singleWord (positiveCode (coordOf P s (lo (hi g)) (hi (hi g)) 0)))

theorem edges_code {g d : Γ → N M} (dg : Num A g) (dd : Num A d) :
    IU823FO.D A (fun t => Edges (g t) (d t)) := by
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const 1)).and (dd.eq ((Num.const 0).cp dg.hi))
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const _)).and <|
      (dd.eq ((Num.const 1).cp (dg.hi.hi.lo.pred.cp dg.hi.hi.hi))).or
      (dd.eq ((Num.const (t2 M)).cp (dg.hi.lo.cp dg.hi.hi.hi)))
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const _)).and (((dg.hi.hi.eq (Num.const 0)).neg).and <|
      IU823FO.D.exN (let n := Num.norm (V.last A);
        dd.up.eq ((Num.const (t3 M)).cp (dg.up.hi.lo.cp (dg.up.hi.hi.cp n)))))
  · exact (dg.lo.eq (Num.const _)).and (dd.eq ((Num.const _).cp dg.hi))

theorem inputs_code (P : RawPlan M) (z s : M.obj)
    {g b : Γ → N M} (dg : Num A g) (db : Num A b) :
    IU823FO.D A (fun t => Inputs P z s (g t) (b t)) := by
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const 0)).and (reads_violation_code P z dg.hi db)
  · exact (dg.lo.eq (Num.const _)).and (db.eq
      (IU4101BasisTransport.retained_code (coord_of_code P s dg.hi.lo dg.hi.hi (Num.const 0))))

theorem actual_raw_mask_bit (P : RawPlan M) {s z x : M.obj} (sa : M.mem s P.a)
    (one : IU4102.succ z s) (xx : M.mem x P.X) (i k : N M) :
    IU4102.row P.O (coordOf P s i k 0).v x ↔ M.mem k.v (read M (read M x s) i.v) := by
  have d := (P.raw _).mp xx
  have rd := legal_read_old d.family sa
  have row := d.successor s z _ rd one
  have mem := legal_read_old row i.ok
  exact (oldRow_test P (coord_of_read P sa i k 0) x).trans
    ((and_iff_right xx).trans (rawTestBit d rd mem one))

theorem edge_descends {g d : N M} (h : Edges g d) : lo d < lo g := by
  have h01 : (0 : N M) < 1 := next _
  have h12 := next (1 : N M)
  have h23 : t2 M < t3 M := next (t2 M)
  have h34 : t3 M < t4 M := next (t3 M)
  have h45 : t4 M < t5 M := next (t4 M)
  rcases h with ⟨r,rfl⟩|⟨r,rfl|rfl⟩|⟨r,_,_,rfl⟩|⟨r,rfl⟩
  · simpa only [lo_cp,r] using h01
  · simpa only [different,lo_cp,r] using (IU823FO.trans h12 h23)
  · simpa only [absent,lo_cp,r] using h23
  · simpa only [witness,lo_cp,r] using h34
  · simpa only [lo_cp,r] using h45

theorem foundation {E : M.obj}
    (ed : ∀ i j : N M, IU4102.val E i.v j.v ↔ Edges i j) :
    IU4101.Founded M.omega E := by
  intro U sub nonempty
  let Occ (l : N M) := ∃ n : N M, lo n = l ∧ M.mem n.v U
  have code : IU823FO.D (base M) (fun x => Occ (asN M x)) := by
    apply IU823FO.D.exN
    let n := Num.norm (V.last (base M))
    exact (n.lo.eq (Num.norm (V.root M)).up).and (n.v.mem (V.const U))
  obtain ⟨x,h⟩ := Classical.not_forall.mp nonempty
  have mem : M.mem x U := Classical.byContradiction h
  let i : N M := ⟨x,sub _ mem⟩
  obtain ⟨l,⟨a,ah,au⟩,minimal⟩ := IU823FO.Machine.least (P:=Occ) code ⟨lo i,i,rfl,mem⟩
  refine ⟨a.v,au,fun j v ju => ?_⟩
  let b : N M := ⟨j,sub _ ju⟩
  exact minimal (lo b) (ah ▸ edge_descends ((ed a b).mp v)) ⟨b,rfl,ju⟩


def InMask (s x : M.obj) (i k : N M) :=
  M.mem k.v (read M (read M x s) i.v)

theorem in_mask_code (s : M.obj) {x : Γ → M.obj} {i k : Γ → N M}
    (dx : V A x) (di : Num A i) (dk : Num A k) :
    D A (fun t => InMask s (x t) (i t) (k t)) :=
  dk.v.mem ((dx.rd (V.const s)).rd di.v)

theorem raw_name_code (z : M.obj) {x : Γ → M.obj} {i : Γ → N M}
    (dx : V A x) (di : Num A i) : RV A (fun t => rawName z (x t) (i t)) :=
  (FnV.rd ((dx.rd (V.const z)).rd di.v)).tape

def LocalWitness (z s x : M.obj) (i j k : N M) :=
  InMask s x i k ∧ rawName z x (pred j) = rawName z x k

def AnyWitness (z s x : M.obj) (i j : N M) :=
  j ≠ 0 ∧ ∃ k : N M, LocalWitness z s x i j k

theorem local_witness_code (z s : M.obj) {x : Γ → M.obj} {i j k : Γ → N M}
    (dx : V A x) (di : Num A i) (dj : Num A j) (dk : Num A k) :
    D A (fun t => LocalWitness z s (x t) (i t) (j t) (k t)) :=
  (in_mask_code s dx di dk).and (((raw_name_code z dx dj.pred).v.eq (raw_name_code z dx dk).v).congr
    (fun _ => ⟨Real.ext,congrArg Real.v⟩))

theorem any_witness_code (z s : M.obj) {x : Γ → M.obj} {i j : Γ → N M}
    (dx : V A x) (di : Num A i) (dj : Num A j) :
    D A (fun t => AnyWitness z s (x t) (i t) (j t)) :=
  ((dj.eq (Num.const 0)).neg).and (D.exN (local_witness_code z s dx.up di.up dj.up (Num.norm (V.last A))))

def Truth (z s x : M.obj) (g : N M) :=
  (lo g = 0 → rawName z x (lo (hi g)) = rawName z x (hi (hi g))) ∧
  (lo g = 1 → rawName z x (lo (hi g)) ≠ rawName z x (hi (hi g))) ∧
  (lo g = t2 M → ¬ InMask s x (lo (hi g)) (hi (hi g))) ∧
  (lo g = t3 M → LocalWitness z s x (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) ∧
  (lo g = t4 M → ¬ AnyWitness z s x (lo (hi g)) (hi (hi g))) ∧
  (lo g = t5 M → AnyWitness z s x (lo (hi g)) (hi (hi g)))

theorem truth_code (z s : M.obj) {x : Γ → M.obj} {g : Γ → N M}
    (dx : V A x) (dg : Num A g) : D A (fun t => Truth z s (x t) (g t)) := by
  let i := dg.hi.lo
  let j := dg.hi.hi
  have re := ((raw_name_code z dx i).v.eq (raw_name_code z dx j).v).congr
    (fun t => ⟨Real.ext,congrArg Real.v⟩)
  exact ((dg.lo.eq (Num.const 0)).imp re).and <|
    ((dg.lo.eq (Num.const 1)).imp re.neg).and <|
    ((dg.lo.eq (Num.const _)).imp (in_mask_code s dx i j).neg).and <|
    ((dg.lo.eq (Num.const _)).imp (local_witness_code z s dx i j.lo j.hi)).and <|
    ((dg.lo.eq (Num.const _)).imp (any_witness_code z s dx i j).neg).and
    ((dg.lo.eq (Num.const _)).imp (any_witness_code z s dx i j))

theorem any_witness_exact (z s x : M.obj) (i j : N M) :
    AnyWitness z s x i j ↔ Holds z x (read M (read M x s) i.v) (nameAt z x j).v := by
  rcases casesN j with rfl|⟨l,rfl⟩
  · exact ⟨fun h => (h.1 rfl).elim, fun h => (dummy_not_selected h).elim⟩
  constructor
  · rintro ⟨_,k,km,e⟩
    refine ⟨k,km,?_⟩
    rw [name_read_vertex,name_read_vertex]
    change (letter (rawName z x l)).v = (letter (rawName z x k)).v
    rw [pred_s] at e
    rw [e]
  · rintro ⟨k,km,e⟩
    refine ⟨sn _,k,km,?_⟩
    rw [name_read_vertex,name_read_vertex] at e
    rw [pred_s]
    exact letter_readback (Real.ext e)


private theorem succ_eq_iff (i j : N M) : S i = S j ↔ i = j :=
  ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_as_succ (M : Model.{u}) : (1 : N M) = S 0 := rfl

attribute [local simp] succ_eq_iff zero_ne_succ sn one_as_succ

theorem eq_truth (z s x : M.obj) (i j : N M) :
    Truth z s x (equ i j) ↔ rawName z x i = rawName z x j := by
  simp [Truth,equ,t2,t3,t4,t5]

theorem diff_truth (z s x : M.obj) (i j : N M) :
    Truth z s x (different i j) ↔ rawName z x i ≠ rawName z x j := by
  simp [Truth,different,t2,t3,t4,t5]

theorem absent_truth (z s x : M.obj) (i k : N M) :
    Truth z s x (absent i k) ↔ ¬ InMask s x i k := by
  simp [Truth,absent,t2,t3,t4,t5]

theorem witness_truth (z s x : M.obj) (i j k : N M) :
    Truth z s x (witness i j k) ↔ LocalWitness z s x i j k := by
  simp [Truth,witness,t2,t3,t4,t5]

theorem none_truth (z s x : M.obj) (i j : N M) :
    Truth z s x (noneFound i j) ↔ ¬ AnyWitness z s x i j := by
  simp [Truth,noneFound,t2,t3,t4,t5]

theorem found_truth (z s x : M.obj) (i j : N M) :
    Truth z s x (found i j) ↔ AnyWitness z s x i j := by
  simp [Truth,found,t2,t3,t4,t5]

def InputHit (P : RawPlan M) (z s R x : M.obj) (g : N M) :=
  ∃ b : N M, Inputs P z s g b ∧ IU4102.row R b.v x

def ChildHit (z s x : M.obj) (g : N M) :=
  ∃ c : N M, Edges g c ∧ Truth z s x c

theorem eq_hits (P : RawPlan M) {C R z s x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (xx : M.mem x P.X) (i j : N M) :
    InputHit P z s R x (equ i j) ↔ rawName z x i ≠ rawName z x j := by
  unfold InputHit
  have h (b : N M) : Inputs P z s (equ i j) b ↔ readsViolation P z (cp i j) b := by
    simp [Inputs,equ,t2]
  exact (exists_congr fun b => and_congr_left' (h b)).trans (pair_violation_rows P basis za zv xx i j)

theorem mask_hits (P : RawPlan M) {C R z s x : M.obj} (basis : Refined P C R)
    (sa : M.mem s P.a) (si : IU4102.succ z s) (xx : M.mem x P.X) (i k : N M) :
    InputHit P z s R x (absent i k) ↔ InMask s x i k := by
  unfold InputHit
  have et (b : N M) :
      Inputs P z s (absent i k) b ↔
        b = singleWord (positiveCode (coordOf P s i k 0)) := by
    simp [Inputs,absent,t2]
  simp only [et,exists_eq_left]
  exact ((basis.single _ _).1).trans (actual_raw_mask_bit P sa si xx i k)

theorem diff_hits (z s x : M.obj) (i j : N M) :
    ChildHit z s x (different i j) ↔ rawName z x i = rawName z x j := by
  unfold ChildHit
  have e (c : N M) : Edges (different i j) c ↔ c = equ i j := by
    simp [Edges,different,equ,t2,t3,t4,t5]
  simp only [e,exists_eq_left,eq_truth]

theorem witness_hits (z s x : M.obj) (i j k : N M) :
    ChildHit z s x (witness i j k) ↔
      (rawName z x (pred j) ≠ rawName z x k ∨ ¬ InMask s x i k) := by
  unfold ChildHit
  have e (c : N M) : Edges (witness i j k) c ↔
    c = different (pred j) k ∨ c = absent i k := by
    simp [Edges,witness,t2,t3,t4,t5]
  constructor
  · rintro ⟨c,h,t⟩
    rcases (e c).mp h with rfl|rfl
    · exact .inl ((diff_truth _ _ _ _ _).mp t)
    · exact .inr ((absent_truth _ _ _ _ _).mp t)
  · rintro (left|right)
    · exact ⟨_,(e _).mpr (.inl rfl),(diff_truth _ _ _ _ _).mpr left⟩
    · exact ⟨_,(e _).mpr (.inr rfl),(absent_truth _ _ _ _ _).mpr right⟩

theorem none_hits (z s x : M.obj) (i j : N M) :
    ChildHit z s x (noneFound i j) ↔ AnyWitness z s x i j := by
  unfold ChildHit
  have e (c : N M) : Edges (noneFound i j) c ↔
    j ≠ 0 ∧ ∃ k : N M, c = witness i j k := by
    simp [Edges,noneFound,t2,t3,t4,t5]
  constructor
  · rintro ⟨c,h,t⟩
    obtain ⟨jn,k,rfl⟩ := (e c).mp h
    exact ⟨jn,k,(witness_truth _ _ _ _ _ _).mp t⟩
  · rintro ⟨jn,k,h⟩
    exact ⟨_,(e _).mpr ⟨jn,k,rfl⟩,(witness_truth _ _ _ _ _ _).mpr h⟩

theorem found_hits (z s x : M.obj) (i j : N M) :
    ChildHit z s x (found i j) ↔ ¬ AnyWitness z s x i j := by
  unfold ChildHit
  have e (c : N M) : Edges (found i j) c ↔ c = noneFound i j := by
    simp [Edges,found,noneFound,t2,t3,t4,t5]
  simp only [e,exists_eq_left,none_truth]


theorem truth_semantics (P : RawPlan M) {C R z s x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (sa : M.mem s P.a)
    (si : IU4102.succ z s) (xx : M.mem x P.X) (g : N M) :
    Truth z s x g ↔ ¬ InputHit P z s R x g ∧ ¬ ChildHit z s x g := by
  have noInput {g : N M} (h0 : lo g ≠ 0) (h2 : lo g ≠ t2 M) : ¬ InputHit P z s R x g := by
    intro ⟨_,e,_⟩
    exact e.elim (fun a => h0 a.1) (fun a => h2 a.1)
  have noChild {g : N M} (h1 : lo g ≠ 1) (h3 : lo g ≠ t3 M)
      (h4 : lo g ≠ t4 M) (h5 : lo g ≠ t5 M) : ¬ ChildHit z s x g := by
    intro ⟨_,e,_⟩
    exact e.elim (fun h => h1 h.1) (fun r =>
      r.elim (fun h => h3 h.1) (fun t => t.elim (fun h => h4 h.1) (fun h => h5 h.1)))
  by_cases h0 : lo g = 0
  · have e : equ (lo (hi g)) (hi (hi g)) = g := by
      unfold equ; rw [pair_split,← h0,pair_split]
    rw [←e,eq_truth,eq_hits P basis za zv xx,and_iff_left (noChild
      (by simp [equ]) (by simp [equ,t2,t3]) (by simp [equ,t2,t3,t4]) (by simp [equ,t2,t3,t4,t5]))]
    exact not_not.symm
  by_cases h1 : lo g = 1
  · have e : different (lo (hi g)) (hi (hi g)) = g := by
      unfold different; rw [pair_split,← h1,pair_split]
    rw [←e,diff_truth,diff_hits,and_iff_right (noInput
      (by simp [different]) (by simp [different,t2]))]
  by_cases h2 : lo g = t2 M
  · have e : absent (lo (hi g)) (hi (hi g)) = g := by
      unfold absent; rw [pair_split,← h2,pair_split]
    rw [←e,absent_truth,mask_hits P basis sa si xx,and_iff_left (noChild
      (by simp [absent,t2]) (by simp [absent,t2,t3]) (by simp [absent,t2,t3,t4])
      (by simp [absent,t2,t3,t4,t5]))]
  by_cases h3 : lo g = t3 M
  · have e : witness (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold witness; rw [pair_split,pair_split,← h3,pair_split]
    rw [←e,witness_truth,witness_hits,and_iff_right (noInput
      (by simp [witness,t2,t3]) (by simp [witness,t2,t3]))]
    unfold LocalWitness
    rw [not_or,not_not,not_not,and_comm]
  by_cases h4 : lo g = t4 M
  · have e : noneFound (lo (hi g)) (hi (hi g)) = g := by
      unfold noneFound; rw [pair_split,← h4,pair_split]
    rw [←e,none_truth,none_hits,and_iff_right (noInput
      (by simp [noneFound,t2,t3,t4]) (by simp [noneFound,t2,t3,t4]))]
  by_cases h5 : lo g = t5 M
  · have e : found (lo (hi g)) (hi (hi g)) = g := by
      unfold found; rw [pair_split,← h5,pair_split]
    rw [←e,found_truth,found_hits,and_iff_right (noInput
      (by simp [found,t2,t3,t4,t5]) (by simp [found,t2,t3,t4,t5]))]
    exact not_not.symm
  · have h1' : lo g ≠ S (0 : N M) := h1
    simp [Truth,h0,h1',h2,h3,h4,h5,noInput h0 h2,noChild h1 h3 h4 h5]

/-- One actual founded Borel circuit for the first-successor rho
    membership bits, for every raw diagram and every physical mask
    and lower tagged letter. This reduces the original Boolean
    tests to physical edge rows and bottom-name equality; it does not
    assume an external test bank or continuity. -/
theorem actual_successor_membership_circuit (P : RawPlan M) {C R z s : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (sa : M.mem s P.a) (si : IU4102.succ z s) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧
      IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        ∀ i j : N M, M.mem (found i j).v t ↔
          Holds z x (read M (read M x s) i.v) (nameAt z x j).v := by
  obtain ⟨E,me,ee⟩ := IU4101Dictionary.actual_matrix Edges edges_code
  obtain ⟨L,ml,el⟩ := IU4101Dictionary.actual_matrix (Inputs P z s) (inputs_code P z s)
  refine ⟨E,L,me,ml,foundation ee,fun x xx => ?_⟩
  obtain ⟨t,tt⟩ := sep M.omega (truth_code z s (V.const x) (Num.norm (V.root M)))
  have tr (i : N M) : M.mem i.v t ↔ Truth z s x i := by
    rw [tt,and_iff_right i.ok,asN_v]
  refine ⟨t,⟨fun i hi => ((tt _).mp hi).1,fun n no => ?_⟩,fun i j =>
    (tr _).trans ((found_truth z s x i j).trans (any_witness_exact z s x i j))⟩
  let i : N M := ⟨n,no⟩
  have il : (∃ j, IU4102.val L n j ∧ IU4102.row R j x) ↔ InputHit P z s R x i := by
    constructor
    · rintro ⟨j,l,h⟩
      let b : N M := ⟨j,(IU4101.matrixType ml l).2⟩
      exact ⟨b,(el i b).mp l,h⟩
    · rintro ⟨j,b,h⟩
      exact ⟨j.v,(el i j).mpr b,h⟩
  have ec : (∃ j, IU4102.val E n j ∧ M.mem j t) ↔ ChildHit z s x i := by
    constructor
    · rintro ⟨j,v,h⟩
      let b : N M := ⟨j,(IU4101.matrixType me v).2⟩
      exact ⟨b,(ee i b).mp v,(tr b).mp h⟩
    · rintro ⟨j,v,h⟩
      exact ⟨j.v,(ee i j).mpr v,(tr j).mpr h⟩
  change M.mem i.v t ↔ _
  exact (tr i).trans ((truth_semantics P basis za zv sa si xx i).trans
    (and_congr (not_congr il.symm) (not_congr ec.symm)))

end IU4101SuccessorCircuit
