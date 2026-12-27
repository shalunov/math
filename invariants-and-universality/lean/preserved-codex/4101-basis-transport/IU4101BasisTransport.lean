import IU4101Dictionary

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101Dictionary Classical
open IU4101FiniteBasis IU4101SignedBasis IU4101DenseMixed
noncomputable section
namespace IU4101BasisTransport
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 11000000
set_option maxRecDepth 8500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def retained (i : N M) := singleWord (positiveCode i)

theorem retained_code {i : Γ → N M} (d : Num A i) :
    Num A (fun t => retained (i t)) := by
  unfold retained singleWord positiveCode
  exact (Num.const 1).tab (show FnV A (fun a _ => S (cp (i a) 0)) from
    (d.up.cp (Num.const 0)).s)

private theorem atomVal {G x y : Γ → M.obj} (dG : V A G) (dx : V A x) (dy : V A y) :
    D A (fun a => IU4102.val (G a) (x a) (y a)) :=
  ((dx.ord dy).mem dG).congr (fun _ => (val_iff _ _ _).symm)

def retest (L : M.obj) (n j : N M) :=
  ∃ i : N M, IU4102.val L n.v i.v ∧ j = retained i

theorem retest_code (L : M.obj) {n j : Γ → N M} (dn : Num A n) (dj : Num A j) :
    D A (fun a => retest L (n a) (j a)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  exact (atomVal (V.const L) dn.up.v i.v).and (dj.up.eq (retained_code i))

/-- Change only the input test matrix so an unchanged original Borel
    circuit is read on the signed finite-cylinder basis. The graph,
    all output tests, node dependency and each truth set are preserved. -/
theorem borel_source_retained {B S T f : M.obj}
    (source : ∀ i : N M, ∀ x, IU4102.row S (retained i).v x ↔ IU4102.row B i.v x)
    (bf : IU4101.Borel M.omega B T f) : IU4101.Borel M.omega S T f := by
  obtain ⟨E,L,O,me,ml,mo,wf,h⟩ := bf
  obtain ⟨L',ml',el⟩ := actual_matrix (retest L) (retest_code L)
  refine ⟨E,L',O,me,ml',mo,wf,fun x y xy => ?_⟩
  obtain ⟨t,e,o⟩ := h x y xy
  refine ⟨t,⟨e.1,fun n hn => ?_⟩,o⟩
  have eq : (∃ j, IU4102.val L n j ∧ IU4102.row B j x) ↔
      ∃ j, IU4102.val L' n j ∧ IU4102.row S j x := by
    let n' : N M := ⟨n,hn⟩
    constructor
    · rintro ⟨j,v,h⟩
      let i : N M := ⟨j,(IU4101.matrixType ml v).2⟩
      exact ⟨(retained i).v,(el n' (retained i)).mpr ⟨i,v,rfl⟩,(source i x).mpr h⟩
    · rintro ⟨j,v,h⟩
      let j' : N M := ⟨j,(IU4101.matrixType ml' v).2⟩
      obtain ⟨i,l,e⟩ := (el n' j').mp v
      exact ⟨i.v,l,(source i x).mp (e ▸ h)⟩
  exact (e.2 n hn).trans (and_congr (not_congr eq) Iff.rfl)


private def twoN (M : Model.{u}) : N M := S 1
private def threeN (M : Model.{u}) : N M := S (twoN M)

private theorem z1 (M : Model.{u}) : (0 : N M) < 1 := next 0
private theorem o2 (M : Model.{u}) : (1 : N M) < twoN M := next 1
private theorem t3 (M : Model.{u}) : twoN M < threeN M := next (twoN M)
private theorem z2 (M : Model.{u}) : (0 : N M) < twoN M := IU823FO.trans (z1 M) (o2 M)
private theorem o3 (M : Model.{u}) : (1 : N M) < threeN M := IU823FO.trans (o2 M) (t3 M)
private theorem z3 (M : Model.{u}) : (0 : N M) < threeN M := IU823FO.trans (z1 M) (o3 M)

private theorem tag_sep (M : Model.{u}) :
    (1 : N M) ≠ 0 ∧ twoN M ≠ 0 ∧ twoN M ≠ 1 ∧
    threeN M ≠ 0 ∧ threeN M ≠ 1 ∧ threeN M ≠ twoN M :=
  ⟨(ne_of_lt (z1 M)).symm,(ne_of_lt (z2 M)).symm,(ne_of_lt (o2 M)).symm,
    (ne_of_lt (z3 M)).symm,(ne_of_lt (o3 M)).symm,(ne_of_lt (t3 M)).symm⟩

def originalNode (i : N M) := cp 0 i
def negativeNode (i : N M) := cp 1 i
def positiveNode (i : N M) := cp (twoN M) i
def meetNode (i : N M) := cp (threeN M) i

def violation (k : N M) :=
  if hi (pred k) = 0 then negativeNode (lo (pred k)) else positiveNode (lo (pred k))

private theorem violation_code {k : Γ → N M} (dk : Num A k) :
    Num A (fun a => violation (k a)) :=
  Num.cond (dk.pred.hi.eq (Num.const 0)) ((Num.const 1).cp dk.pred.lo)
    ((Num.const (twoN M)).cp dk.pred.lo)

def Edge (E O : M.obj) (i j : N M) : Prop :=
  if lo i = 0 then lo j = 0 ∧ IU4102.val E (hi i).v (hi j).v
  else if lo i = 1 then lo j = 0 ∧ IU4102.val O (hi i).v (hi j).v
  else if lo i = twoN M then j = negativeNode (hi i)
  else if lo i = threeN M then
    ∃ k : N M, k < lo (hi i) ∧ look (hi i) k ≠ 0 ∧ j = violation (look (hi i) k)
  else False

private theorem branch_code {p q r : Γ → Prop} (dp : D A p) (dq : D A q) (dr : D A r)
    [DecidablePred p] : D A (fun a => if p a then q a else r a) :=
  ((dp.and dq).or (dp.neg.and dr)).congr fun a => by by_cases h : p a <;> simp [h]

theorem edge_code (E O : M.obj) {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    D A (fun a => Edge E O (i a) (j a)) := by
  unfold Edge
  apply branch_code (di.lo.eq (Num.const 0))
  · exact (dj.lo.eq (Num.const 0)).and (atomVal (V.const E) di.hi.v dj.hi.v)
  apply branch_code (di.lo.eq (Num.const 1))
  · exact (dj.lo.eq (Num.const 0)).and (atomVal (V.const O) di.hi.v dj.hi.v)
  apply branch_code (di.lo.eq (Num.const (twoN M)))
  · exact dj.eq ((Num.const 1).cp di.hi)
  apply branch_code (di.lo.eq (Num.const (threeN M))) _ (D.no A)
  apply D.exN
  let k := Num.norm (V.last A)
  let w := di.up.hi.look k
  exact (k.lt di.up.hi.lo).and ((w.eq (Num.const 0)).neg.and (dj.up.eq (violation_code w)))

def Input (L : M.obj) (i j : N M) := lo i = 0 ∧ IU4102.val L (hi i).v j.v

theorem input_code (L : M.obj) {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    D A (fun a => Input L (i a) (j a)) :=
  (di.lo.eq (Num.const 0)).and (atomVal (V.const L) di.hi.v dj.v)

private theorem edge_down {E O : M.obj} {i j : N M} (h : Edge E O i j) :
    lo j < lo i ∨ (lo i = 0 ∧ lo j = 0 ∧ IU4102.val E (hi i).v (hi j).v) := by
  unfold Edge at h
  split at h
  · exact .inr ⟨by assumption,h⟩
  split at h
  · rename_i a
    exact .inl (by rw [h.1,a]; exact z1 M)
  split at h
  · rename_i a
    exact .inl (by rw [h,a]; unfold negativeNode; rw [lo_cp]; exact o2 M)
  split at h
  · rename_i a
    obtain ⟨k,_,_,rfl⟩ := h
    apply Or.inl
    rw [a]
    unfold violation negativeNode positiveNode
    split
    · rw [lo_cp]; exact o3 M
    · rw [lo_cp]; exact t3 M
  · exact h.elim

private theorem minimum_tag {U : M.obj} (us : M.sub U M.omega) (un : ¬ IU4102.void U) :
    ∃ i : N M, M.mem i.v U ∧ ∀ j : N M, M.mem j.v U → lo i ≤ lo j := by
  let p := fun x : N M => ∃ i : N M, lo i = x ∧ M.mem i.v U
  have d : D (base M) (fun x => p (asN M x)) := by
    apply D.exN
    let i := Num.norm (V.last (base M))
    exact (i.lo.eq (Num.norm (V.root M)).up).and (i.v.mem (V.const U))
  obtain ⟨x,hx⟩ : ∃ x : M.obj, M.mem x U := by
    obtain ⟨x,hx⟩ := Classical.not_forall.mp un
    exact ⟨x,Classical.byContradiction hx⟩
  let x' : N M := ⟨x,us x hx⟩
  obtain ⟨_,⟨i,ri,hi⟩,m⟩ := IU823FO.Machine.least (P:=p) d ⟨lo x',x',rfl,hx⟩
  exact ⟨i,hi,fun j hj => (total _ _).resolve_right (fun q => m _ (ri ▸ q) ⟨j,rfl,hj⟩)⟩

theorem extended_foundation {E O E' : M.obj} (wf : IU4101.Founded M.omega E)
    (me' : IU4101.Matrix M.omega E')
    (edge : ∀ i j : N M, IU4102.val E' i.v j.v ↔ Edge E O i j) :
    IU4101.Founded M.omega E' := by
  intro U us un
  obtain ⟨i,iu,im⟩ := minimum_tag us un
  by_cases v : lo i = 0
  · let old := fun x : M.obj => M.mem (originalNode (asN M x)).v U
    have d : D (base M) old :=
      (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U))
    obtain ⟨V,hV⟩ := sep M.omega d
    have e (j : N M) : M.mem j.v V ↔ M.mem (originalNode j).v U := by
      rw [hV]
      unfold old
      rw [asN_v,and_iff_right j.ok]
    have ei : originalNode (hi i) = i := by unfold originalNode; rw [←v,pair_split]
    have vV : M.mem (hi i).v V := (e _).mpr (ei.symm ▸ iu)
    obtain ⟨k,hk,min⟩ := wf V (fun x h => ((hV x).mp h).1) (fun b => b _ vV)
    let k' : N M := ⟨k,((hV k).mp hk).1⟩
    refine ⟨(originalNode k').v,(e k').mp hk,fun j v' ju => ?_⟩
    let j' : N M := ⟨j,(IU4101.matrixType me' v').2⟩
    have u := (edge (originalNode k') j').mp v'
    unfold Edge originalNode at u
    simp only [lo_cp,hi_cp] at u
    have h : originalNode (hi j') = j' := by unfold originalNode; rw [←u.1,pair_split]
    exact min (hi j').v u.2 ((e _).mpr (h.symm ▸ ju))
  · refine ⟨i.v,iu,fun j e ju => ?_⟩
    let j' : N M := ⟨j,(IU4101.matrixType me' e).2⟩
    exact (edge_down ((edge i j').mp e)).elim (fun b => nlt (im j' ju) b) (fun b => v b.1)



def Truth (O t T y : M.obj) (n : N M) : Prop :=
  if lo n = 0 then M.mem (hi n).v t
  else if lo n = 1 then ¬ IU4101.Reads M.omega O t (hi n).v
  else if lo n = twoN M then IU4101.Reads M.omega O t (hi n).v
  else if lo n = threeN M then IU4102.row T (hi n).v y
  else True

private theorem rowCode {B k x : Γ → M.obj} (db : V A B) (dk : V A k) (dx : V A x) :
    D A (fun a => IU4102.row (B a) (k a) (x a)) := by
  apply D.congr (q:=fun a => IU4102.row (B a) (k a) (x a)) (p:=fun a =>
    ∃ U, M.atPair (B a) (k a) U ∧ M.mem (x a) U)
  · apply D.ex
    exact (((dk.up).ord (V.last A)).mem db.up).and (dx.up.mem (V.last A))
  · intro a
    unfold IU4102.row
    exact exists_congr fun U => and_congr_left' (val_iff _ _ _).symm

private theorem readsCode (O t : M.obj) {i : Γ → N M} (di : Num A i) :
    D A (fun a => IU4101.Reads M.omega O t (i a).v) := by
  let p := fun a (n : N M) => IU4102.val O (i a).v n.v ∧ M.mem n.v t
  have d : D A (fun a => ∃ n : N M, p a n) := by
    apply D.exN
    let n := Num.norm (V.last A)
    exact (atomVal (V.const O) di.up.v n.v).and (n.v.mem (V.const t))
  exact d.congr fun a =>
    ⟨fun ⟨n,v,h⟩ => ⟨n.v,n.ok,v,h⟩,fun ⟨n,h,v,e⟩ => ⟨⟨n,h⟩,v,e⟩⟩

theorem truth_code (O t T y : M.obj) {n : Γ → N M} (dn : Num A n) :
    D A (fun a => Truth O t T y (n a)) := by
  unfold Truth
  exact branch_code (dn.lo.eq (Num.const 0)) (dn.hi.v.mem (V.const t))
    (branch_code (dn.lo.eq (Num.const 1)) (readsCode O t dn.hi).neg
    (branch_code (dn.lo.eq (Num.const (twoN M))) (readsCode O t dn.hi)
    (branch_code (dn.lo.eq (Num.const (threeN M)))
      (rowCode (V.const T) dn.hi.v (V.const y)) ((D.no A).neg.congr (fun _ => by simp)))))

private theorem original_truth (O t T y : M.obj) (i : N M) :
    Truth O t T y (originalNode i) ↔ M.mem i.v t := by
  simp [Truth,originalNode]

private theorem negative_truth (O t T y : M.obj) (i : N M) :
    Truth O t T y (negativeNode i) ↔ ¬ IU4101.Reads M.omega O t i.v := by
  have e := (ne_of_lt (z1 M)).symm
  simp [Truth,negativeNode,e]

private theorem positive_truth (O t T y : M.obj) (i : N M) :
    Truth O t T y (positiveNode i) ↔ IU4101.Reads M.omega O t i.v := by
  obtain ⟨_,a,b,_⟩ := tag_sep M
  simp [Truth,positiveNode,a,b]

private theorem meet_truth (O t T y : M.obj) (i : N M) :
    Truth O t T y (meetNode i) ↔ IU4102.row T i.v y := by
  obtain ⟨_,_,_,a,b,c⟩ := tag_sep M
  simp [Truth,meetNode,a,b,c]

private theorem violation_truth {X T C S O t y : M.obj}
    (hr : ∀ i : N M, IU4102.row T i.v y ↔ IU4101.Reads M.omega O t i.v)
    (sign : ∀ k : N M, ∀ x, IU4102.row C k.v x ↔ M.mem x X ∧ signed T x k)
    (hy : M.mem y X) (n : N M) :
    Truth O t S y (violation n) ↔ ¬ IU4102.row C (pred n).v y := by
  unfold violation
  rw [sign,and_iff_right hy]
  unfold signed
  by_cases h : hi (pred n) = 0
  · simp only [h,ite_true,negative_truth,←hr]
  · simp only [h,ite_false,positive_truth,←hr,not_not]

/-- The finite signed target lift has a new truth set for each original
    run. Only three extra finite levels are added to the old circuit;
    old truth values are embedded unchanged. -/
theorem extended_eval {X B T C S x y E L O E' L' t : M.obj}
    (hy : M.mem y X)
    (sign : ∀ k : N M, ∀ y, IU4102.row C k.v y ↔ M.mem y X ∧ signed T y k)
    (sfin : ∀ k : N M, ∀ y, IU4102.row S k.v y ↔ M.mem y X ∧ AllTests C y k)
    (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (me' : IU4101.Matrix M.omega E') (ml' : IU4101.Matrix M.omega L')
    (edge : ∀ i j : N M, IU4102.val E' i.v j.v ↔ Edge E O i j)
    (inp : ∀ i j : N M, IU4102.val L' i.v j.v ↔ Input L i j)
    (ev : IU4101.Eval M.omega B E L x t)
    (out : ∀ j : N M, IU4102.row T j.v y ↔ IU4101.Reads M.omega O t j.v) :
    ∃ t', IU4101.Eval M.omega B E' L' x t' ∧
      ∀ n : N M, M.mem n.v t' ↔ Truth O t S y n := by
  obtain ⟨t',et⟩ := sep M.omega (truth_code O t S y (Num.norm (V.root M)))
  have tr (n : N M) : M.mem n.v t' ↔ Truth O t S y n := by
    rw [et,asN_v,and_iff_right n.ok]
  have etests (n : N M) : (∃ j, IU4102.val L' n.v j ∧ IU4102.row B j x) ↔
      lo n = 0 ∧ ∃ j, IU4102.val L (hi n).v j ∧ IU4102.row B j x := by
    constructor
    · rintro ⟨j,v,h⟩
      let j' : N M := ⟨j,(IU4101.matrixType ml' v).2⟩
      obtain ⟨z,l⟩ := (inp n j').mp v
      exact ⟨z,j,l,h⟩
    · rintro ⟨z,j,v,h⟩
      let j' : N M := ⟨j,(IU4101.matrixType ml v).2⟩
      exact ⟨j,(inp n j').mpr ⟨z,v⟩,h⟩
  have echild (n : N M) : (∃ j, IU4102.val E' n.v j ∧ M.mem j t') ↔
      ∃ j : N M, Edge E O n j ∧ Truth O t S y j := by
    constructor
    · rintro ⟨j,v,h⟩
      let j' : N M := ⟨j,(IU4101.matrixType me' v).2⟩
      exact ⟨j',(edge _ _).mp v,(tr _).mp h⟩
    · exact fun ⟨j,e,h⟩ => ⟨j.v,(edge _ _).mpr e,(tr _).mpr h⟩
  have read (n : N M) :
      (∃ j : N M, lo j = 0 ∧ IU4102.val O (hi n).v (hi j).v ∧ Truth O t S y j) ↔
          IU4101.Reads M.omega O t (hi n).v := by
    constructor
    · rintro ⟨j,z,l,h⟩
      have e : originalNode (hi j) = j := by unfold originalNode; rw [←z,pair_split]
      exact ⟨(hi j).v,(hi j).ok,l,(original_truth O t S y _).mp (e.symm ▸ h)⟩
    · rintro ⟨j,h,v,tj⟩
      let j' : N M := ⟨j,h⟩
      exact ⟨originalNode j',lo_cp _ _,by rw [originalNode,hi_cp]; exact v,
        (original_truth O t S y _).mpr tj⟩
  refine ⟨t',⟨fun j h => ((et j).mp h).1,fun j jw => ?_⟩,tr⟩
  let n : N M := ⟨j,jw⟩
  change M.mem n.v t' ↔
    (¬ ∃ j, IU4102.val L' n.v j ∧ IU4102.row B j x) ∧
    (¬ ∃ j, IU4102.val E' n.v j ∧ M.mem j t')
  rw [tr,etests,echild]
  by_cases z : lo n = 0
  · have eq : (∃ j : N M, Edge E O n j ∧ Truth O t S y j) ↔
        ∃ j, IU4102.val E (hi n).v j ∧ M.mem j t := by
      constructor
      · rintro ⟨j,v,h⟩
        have ⟨u,l⟩ : lo j = 0 ∧ IU4102.val E (hi n).v (hi j).v := by simpa [Edge,z] using v
        have e : originalNode (hi j) = j := by unfold originalNode; rw [←u,pair_split]
        exact ⟨_,l,(original_truth O t S y _).mp (e.symm ▸ h)⟩
      · rintro ⟨j,v,h⟩
        let j' : N M := ⟨j,(IU4101.matrixType me v).2⟩
        exact ⟨originalNode j',by simpa [Edge,z,originalNode] using v,(original_truth O t S y _).mpr h⟩
    have t0 : Truth O t S y n ↔ M.mem (hi n).v t := by
      simp only [Truth,z,ite_true]
    simp only [z,true_and]
    rw [t0,eq]
    exact ev.2 (hi n).v (hi n).ok
  have s01 := tag_sep M
  obtain ⟨n10,n20,n21,n30,n31,n32⟩ := s01
  simp only [z,false_and,not_false_eq_true,true_and]
  by_cases o : lo n = 1
  · have eq : (∃ j : N M, Edge E O n j ∧ Truth O t S y j) ↔ IU4101.Reads M.omega O t (hi n).v := by
      simpa only [Edge,o,n10,ite_false,ite_true,and_assoc] using read n
    have t1 : Truth O t S y n ↔ ¬ IU4101.Reads M.omega O t (hi n).v := by
      simp only [Truth,o,n10,ite_false,ite_true]
    rw [t1,eq]
  by_cases two : lo n = twoN M
  · have t2 : Truth O t S y n ↔ IU4101.Reads M.omega O t (hi n).v := by
      simp only [Truth,two,n20,n21,ite_false,ite_true]
    have e2 (j : N M) : Edge E O n j ↔ j = negativeNode (hi n) := by
      simp only [Edge,two,n20,n21,ite_false,ite_true]
    have hits : (∃ j, Edge E O n j ∧ Truth O t S y j) ↔
          ¬ IU4101.Reads M.omega O t (hi n).v := by
      constructor
      · rintro ⟨j,ej,tj⟩
        exact (negative_truth O t S y _).mp ((e2 j).mp ej ▸ tj)
      · intro h
        exact ⟨negativeNode (hi n),(e2 _).mpr rfl,(negative_truth O t S y _).mpr h⟩
    rw [t2,hits,not_not]
  by_cases three : lo n = threeN M
  · have e (k : N M) : Truth O t S y (violation k) ↔ ¬ IU4102.row C (pred k).v y :=
      violation_truth out sign hy k
    have t3 : Truth O t S y n ↔
        ∀ k : N M, k < lo (hi n) → look (hi n) k ≠ 0 →
          IU4102.row C (pred (look (hi n) k)).v y := by
      simp only [Truth,three,n30,n31,n32,ite_false,ite_true,sfin,and_iff_right hy,AllTests,Test]
    have e3 (j : N M) : Edge E O n j ↔
        ∃ k : N M, k < lo (hi n) ∧ look (hi n) k ≠ 0 ∧
          j = violation (look (hi n) k) := by
      simp only [Edge,three,n30,n31,n32,ite_false,ite_true]
    rw [t3]
    constructor
    · intro a
      rintro ⟨j,v,h⟩
      obtain ⟨k,kf,kb,jv⟩ := (e3 j).mp v
      exact (e _).mp (jv ▸ h) (a k kf kb)
    · intro a k hk kk
      apply Classical.byContradiction
      intro no
      exact a ⟨violation (look (hi n) k),(e3 _).mpr ⟨k,hk,kk,rfl⟩,(e _).mpr no⟩
  · simp [Truth,Edge,z,o,two,three]

/-- Compile each finite signed target test into a three-level extension
    of the actual old Borel circuit, with its underlying graph unchanged. -/
theorem borel_target_signed {X B T C S f : M.obj}
    (typing : ∀ x y, IU4102.val f x y → M.mem y X)
    (sign : ∀ k : N M, ∀ y, IU4102.row C k.v y ↔ M.mem y X ∧ signed T y k)
    (sfin : ∀ k : N M, ∀ y, IU4102.row S k.v y ↔ M.mem y X ∧ AllTests C y k)
    (bf : IU4101.Borel M.omega B T f) : IU4101.Borel M.omega B S f := by
  obtain ⟨E,L,O,me,ml,mo,wf,h⟩ := bf
  obtain ⟨E',me',ee⟩ := actual_matrix (Edge E O) (edge_code E O)
  obtain ⟨L',ml',el⟩ := actual_matrix (Input L) (input_code L)
  obtain ⟨O',mo',eo⟩ := actual_matrix (fun i j : N M => j = meetNode i)
    (fun {_ _ _ _} di dj => dj.eq ((Num.const (threeN M)).cp di))
  refine ⟨E',L',O',me',ml',mo',extended_foundation wf me' ee,fun x y v => ?_⟩
  obtain ⟨t,ev,out⟩ := h x y v
  obtain ⟨t',ev',tr⟩ := extended_eval (typing x y v) sign sfin me ml me' ml' ee el ev
    (fun j => out j.v j.ok)
  refine ⟨t',ev',fun k hk => ?_⟩
  let k' : N M := ⟨k,hk⟩
  change IU4102.row S k'.v y ↔ IU4101.Reads M.omega O' t' k'.v
  rw [←meet_truth O t S y k',←tr (meetNode k')]
  constructor
  · intro hy
    exact ⟨(meetNode k').v,(meetNode k').ok,(eo k' (meetNode k')).mpr rfl,hy⟩
  · rintro ⟨j,hj,ej,tj⟩
    let j' : N M := ⟨j,hj⟩
    have e := (eo k' j').mp ej
    change M.mem j'.v t' at tj
    exact e ▸ tj

/-- The same old internally represented function admits its Borel
    circuit on the true signed finite bases of both unchanged carriers. -/
theorem borel_signed_bases {X Y B T f : M.obj}
    (b : IU4101.Basic M.omega X B) (t : IU4101.Basic M.omega Y T)
    (graph : IU4102.graph f (IU4102.el X) (IU4102.el Y))
    (bf : IU4101.Borel M.omega B T f) :
    ∃ BS TS, IU4101.Basic M.omega X BS ∧ IU4101.Basic M.omega Y TS ∧
      IU4101.Borel M.omega BS TS f := by
  obtain ⟨_,BS,_,bs,_,_,br,_⟩ := actual_signed_finite_basis b
  obtain ⟨TC,TS,_,ts,tr,tf,_,_⟩ := actual_signed_finite_basis t
  have typed : ∀ x y, IU4102.val f x y → M.mem y Y :=
    fun _ _ h => (IU4103.typed graph h).2
  exact ⟨BS,TS,bs,ts,borel_target_signed (C:=TC) typed tr tf
    (borel_source_retained (fun i x => (br i x).1) bf)⟩

end IU4101BasisTransport
