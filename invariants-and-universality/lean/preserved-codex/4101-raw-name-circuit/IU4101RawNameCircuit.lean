import IU4101BottomRecords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101SignedBasis IU4101BottomBoard IU4101RawCoordinates IU4101RawPayload Classical
noncomputable section
namespace IU4101RawNameCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def rawName (z x : M.obj) (k : N M) :=
  IU4101ProductRows.zeroEncode (read M (read M x z) k.v)

theorem raw_bit_coord (P : RawPlan M) {z x : M.obj} (iz : IU4102.void z)
    {r : N M} (ri : IU4102.val P.I z r.v) (k n : N M) :
    bit (rawName z x k) n = binaryDigit x P.I (coord r k n) := by
  have h : Inside (val M (read M (read M x z) k.v)) :=
    graph_exists ((FnV.rd (V.const _)).call (Num.norm (V.root M)))
  unfold rawName IU4101ProductRows.zeroEncode
  rw [h.bit_tape]
  simp [binaryDigit,iz,digit,datum,coord,lo_cp,hi_cp,rank_spec P.one ri]

theorem actual_raw_bit (P : RawPlan M) {z x : M.obj} (za : M.mem z P.a)
    (zv : IU4102.void z) (hx : M.mem x P.X) (k n b : N M) :
    IU4102.row P.O (coordOf P z k n b).v x ↔ bit (rawName z x k) n = b := by
  obtain ⟨e,er⟩ := IU4103.total P.index za
  let r : N M := ⟨e,(IU4103.typed P.index er).2⟩
  have h := (raw_readback (r:=r) (k:=k) (n:=n) (m:=b) P.H P.hw ((P.raw _).mp hx) P.one za er).1 zv
  rw [oldRow_test P (coord_of_read P za k n b),and_iff_right hx,h,raw_bit_coord P (r:=r) zv er]
  exact ⟨N.ext,congrArg N.v⟩

def pairWord (j k : N M) :=
  tab (S 1) (fun i => if i = 0 then S (positiveCode j) else S (positiveCode k))

theorem pair_word_code {j k : Γ → N M} (dj : Num A j) (dk : Num A k) :
    Num A (fun t => pairWord (j t) (k t)) :=
  (Num.const (S 1)).tab (show FnV A (fun t i =>
    if i = 0 then S (positiveCode (j t)) else S (positiveCode (k t))) from
    Num.cond ((Num.norm (V.last A)).eq (Num.const 0)) ((dj.up.cp (Num.const 0)).s)
      ((dk.up.cp (Num.const 0)).s))

theorem pair_word_rows (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    {x : M.obj} (hx : M.mem x P.X) (j k : N M) :
    IU4102.row R (pairWord j k).v x ↔ IU4102.row P.O j.v x ∧ IU4102.row P.O k.v x := by
  let f (i : N M) := if i = 0 then S (positiveCode j) else S (positiveCode k)
  have d : Inside f := graph_exists (Num.cond ((Num.norm (V.root M)).eq (Num.const 0))
    (((Num.const j).cp (Num.const 0)).s) (((Num.const k).cp (Num.const 0)).s))
  rw [basis.rows, and_iff_right hx]
  change AllTests C x (tab (S 1) f) ↔ _
  unfold AllTests
  have step (i : N M) (hi : i < lo (tab (S 1) f)) :
      Test C x (look (tab (S 1) f) i) ↔
      if i = 0 then IU4102.row P.O j.v x else IU4102.row P.O k.v x := by
    have il : i < S (1 : N M) := by rwa [lo_tab] at hi
    rw [look_tab d il]
    unfold f
    by_cases e : i = 0
    · rw [ite_eq_left e,ite_eq_left e]
      change Test C x (S (positiveCode j)) ↔ _
      simp [Test,sn]
      simpa only [singleton_test] using
        (((basis.rows (singleWord (positiveCode j)) x).trans (and_iff_right hx)).symm.trans
          (basis.single j x).1)
    · rw [ite_eq_right e,ite_eq_right e]
      change Test C x (S (positiveCode k)) ↔ _
      simp [Test,sn]
      simpa only [singleton_test] using
        (((basis.rows (singleWord (positiveCode k)) x).trans (and_iff_right hx)).symm.trans
          (basis.single k x).1)
  constructor
  · intro h
    have a : (0 : N M) < lo (tab (S 1) f) := by
      rw [lo_tab]; exact IU823FO.trans (next 0) (next 1)
    have b : (1 : N M) < lo (tab (S 1) f) := by rw [lo_tab]; exact next 1
    exact ⟨by simpa using (step 0 a).mp (h 0 a),
      by simpa only [ite_eq_right nz] using (step 1 b).mp (h 1 b)⟩
  · intro h i hi
    apply (step i hi).mpr
    split
    · exact h.1
    · exact h.2

def pairViolation (P : RawPlan M) (z : M.obj) (k l n : N M) (reverse : Bool) : N M :=
  pairWord (coordOf P z k n (if reverse then 1 else 0))
    (coordOf P z l n (if reverse then 0 else 1))

theorem pair_violation_code (P : RawPlan M) (z : M.obj) (r : Bool)
    {k l n : Γ → N M} (dk : Num A k) (dl : Num A l) (dn : Num A n) :
    Num A (fun t => pairViolation P z (k t) (l t) (n t) r) :=
  pair_word_code (coord_of_code P z dk dn (Num.const _)) (coord_of_code P z dl dn (Num.const _))

def readsViolation (P : RawPlan M) (z : M.obj) (i b : N M) :=
  ∃ n : N M, b = pairViolation P z (lo i) (hi i) n false ∨
    b = pairViolation P z (lo i) (hi i) n true

theorem reads_violation_code (P : RawPlan M) (z : M.obj) {i b : Γ → N M}
    (di : Num A i) (db : Num A b) : D A (fun t => readsViolation P z (i t) (b t)) := by
  apply D.exN
  let n := Num.norm (V.last A)
  exact (db.up.eq (pair_violation_code P z false di.lo.up di.hi.up n)).or
    (db.up.eq (pair_violation_code P z true di.lo.up di.hi.up n))

theorem bit_cases (r : Real M) (n : N M) : bit r n = 0 ∨ bit r n = 1 := by
  unfold bit
  by_cases h : M.mem n.v r.v <;> simp [h]

theorem pair_violation_rows (P : RawPlan M) {C R z x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X) (k l : N M) :
    (∃ b : N M, readsViolation P z (cp k l) b ∧ IU4102.row R b.v x) ↔
      rawName z x k ≠ rawName z x l := by
  constructor
  · rintro ⟨b,⟨n,e|e⟩,h⟩ <;> subst b <;>
      rw [lo_cp,hi_cp,pairViolation,pair_word_rows P basis hx,actual_raw_bit P za zv hx,
        actual_raw_bit P za zv hx] at h
    · exact fun e => nz (h.2.symm.trans ((congrArg (fun r => bit r n) e).symm.trans h.1))
    · exact fun e => nz (h.1.symm.trans ((congrArg (fun r => bit r n) e).trans h.2))
  · intro ne
    have h : ∃ n : N M, bit (rawName z x k) n ≠ bit (rawName z x l) n :=
      Classical.byContradiction (fun e => ne (Real.by_bit
        (fun n => Classical.byContradiction (fun d => e ⟨n,d⟩))))
    obtain ⟨n,e⟩ := h
    rcases bit_cases (rawName z x k) n with hk|hk <;>
      rcases bit_cases (rawName z x l) n with hl|hl
    · exact (e (hk.trans hl.symm)).elim
    · refine ⟨pairViolation P z k l n false,⟨n,.inl (by rw [lo_cp,hi_cp])⟩,?_⟩
      exact (pair_word_rows P basis hx _ _).mpr
        ⟨(actual_raw_bit P za zv hx _ _ _).mpr hk,(actual_raw_bit P za zv hx _ _ _).mpr hl⟩
    · refine ⟨pairViolation P z k l n true,⟨n,.inr (by rw [lo_cp,hi_cp])⟩,?_⟩
      exact (pair_word_rows P basis hx _ _).mpr
        ⟨(actual_raw_bit P za zv hx _ _ _).mpr hk,(actual_raw_bit P za zv hx _ _ _).mpr hl⟩
    · exact (e (hk.trans hl.symm)).elim

theorem row_code {R x : Γ → M.obj} {j : Γ → N M}
    (dR : V A R) (dx : V A x) (dj : Num A j) :
    D A (fun t => IU4102.row (R t) (j t).v (x t)) := by
  apply D.congr (_ : D A (fun t =>
    ∃ u, M.atPair (R t) (j t).v u ∧ M.mem (x t) u))
    (fun _ => exists_congr fun u => and_congr_left' (val_iff _ _ u).symm)
  apply D.ex
  let u := V.last A
  exact ((dj.up.v.ord u).mem dR.up).and (dx.up.mem u)

theorem empty_matrix (M : Model.{u}) : IU4101.Matrix M.omega M.empty :=
  fun v hv => (M.empty_spec v hv).elim

theorem empty_edge (a b : M.obj) : ¬ IU4102.val M.empty a b := by
  rintro ⟨p,pm,_⟩
  exact M.empty_spec p pm

theorem empty_founded (M : Model.{u}) : IU4101.Founded M.omega M.empty := by
  intro U _ nonempty
  obtain ⟨i,h⟩ := Classical.not_forall.mp nonempty
  exact ⟨i,Classical.byContradiction h,fun j v => (empty_edge i j v).elim⟩

/-- One genuine internal circuit complementing a fixed union of
    actual basis rows at every represented output index. -/
theorem actual_negated_union_circuit (R : M.obj) (bad : N M → N M → Prop)
    (dbad : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
      D A (fun t => bad (i t) (j t))) :
    ∃ L, IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega M.empty ∧
      ∀ x, ∃ t, IU4101.Eval M.omega R M.empty L x t ∧
        ∀ i : N M, M.mem i.v t ↔ ¬ ∃ j : N M, bad i j ∧ IU4102.row R j.v x := by
  obtain ⟨L,ml,eL⟩ := IU4101Dictionary.actual_matrix bad dbad
  refine ⟨L,ml,empty_founded M,fun x => ?_⟩
  let Sat (a : M.obj) :=
    ¬ ∃ j : N M, bad (asN M a) j ∧ IU4102.row R j.v x
  have dS : D (base M) Sat := by
    apply D.neg
    apply D.exN
    let j := Num.norm (V.last (base M))
    exact (dbad (Num.norm (V.root M)).up j).and
      (row_code (V.const R) (V.const x) j)
  obtain ⟨t,tt⟩ := sep M.omega dS
  have equiv (i : N M) :
      (∃ j, IU4102.val L i.v j ∧ IU4102.row R j x) ↔
        (∃ j : N M, bad i j ∧ IU4102.row R j.v x) := by
    constructor
    · rintro ⟨j,v,g⟩
      let b : N M := ⟨j,(IU4101.matrixType ml v).2⟩
      exact ⟨b,(eL i b).mp v,g⟩
    · rintro ⟨j,v,g⟩
      exact ⟨j.v,(eL i j).mpr v,g⟩
  refine ⟨t,⟨fun i hi => ((tt i).mp hi).1,fun i iw => ?_⟩,?_⟩
  · let k : N M := ⟨i,iw⟩
    change M.mem i t ↔ (¬ ∃ j, IU4102.val L i j ∧ IU4102.row R j x) ∧
      (¬ ∃ j, IU4102.val M.empty i j ∧ M.mem j t)
    rw [tt,and_iff_right (show M.mem i M.omega from iw)]
    unfold Sat
    rw [show asN M i = k from asN_v k]
    change (¬ ∃ j : N M, bad k j ∧ IU4102.row R j.v x) ↔
      (¬ ∃ j, IU4102.val L k.v j ∧ IU4102.row R j x) ∧ (¬ ∃ j, IU4102.val M.empty k.v j ∧ M.mem j t)
    exact ⟨fun h => ⟨(not_congr (equiv k)).mpr h,fun ⟨j,e,_⟩ => empty_edge k.v j e⟩,
      fun h => (not_congr (equiv k)).mp h.1⟩
  · intro i
    rw [tt,and_iff_right i.ok]
    unfold Sat
    rw [asN_v]

/-- A single actual old-style internal Borel truth circuit reads all
    equalities of raw rank-zero real names at once. Each output is the
    complement of the union of the two signed mismatch cylinders at
    every physical bit; the circuit has no dependencies on the input. -/
theorem actual_raw_name_equality_circuit (P : RawPlan M) {C R z : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z) :
    ∃ L, IU4101.Matrix M.omega L ∧
      IU4101.Founded M.omega M.empty ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R M.empty L x t ∧
        ∀ i j : N M, M.mem (cp i j).v t ↔ rawName z x i = rawName z x j := by
  obtain ⟨L,ml,wf,go⟩ := actual_negated_union_circuit R (readsViolation P z) (reads_violation_code P z)
  refine ⟨L,ml,wf,fun x hx => ?_⟩
  obtain ⟨t,ev,rd⟩ := go x
  exact ⟨t,ev,fun i j => (rd (cp i j)).trans (not_congr
    (pair_violation_rows P basis za zv hx i j) |>.trans
      ⟨Classical.byContradiction,fun h ne => ne h⟩)⟩

open IU4101BottomWords IU4101BottomRecords

theorem name_at_compare (z x : M.obj) (i j : N M) :
    (nameAt z x i).v = (nameAt z x j).v ↔
      (i = 0 ∧ j = 0) ∨
      (i ≠ 0 ∧ j ≠ 0 ∧ rawName z x (pred i) = rawName z x (pred j)) := by
  constructor
  · intro e
    have u := Real.ext e
    by_cases h : i = 0
    · by_cases k : j = 0
      · exact .inl ⟨h,k⟩
      · exact (dummy_ne_letter _ (by simpa [nameAt,h,k,rawName] using u)).elim
    · by_cases k : j = 0
      · exact (dummy_ne_letter _ (by simpa [nameAt,h,k,rawName] using u.symm)).elim
      · exact .inr ⟨h,k, letter_readback (by simpa [nameAt,h,k,rawName] using u)⟩
  · rintro (⟨rfl,rfl⟩|⟨h,k,e⟩)
    · rfl
    · have eq := congrArg (fun v => (letter v).v) e
      simpa [nameAt,h,k,rawName] using eq

theorem bit_word_inputs (z x : M.obj) (a : N M) :
    ∀ j : N M, j < lo a → read M (wordAt z x a) j.v = (nameAt z x (look a j)).v := by
  intro j hj
  rw [(word_at_is_word z x a).2 _ hj,asN_v]

theorem payload_equal_exact {P K : M.obj} (raw : IU311Internal.Raw M P K)
    (z x : M.obj) (i j : N M) :
    outputAt P z x i = outputAt P z x j ↔
      lo i = lo j ∧ lo (hi i) = lo (hi j) ∧
        ∀ p : N M, p < lo (hi i) →
          (nameAt z x (look (hi i) p)).v = (nameAt z x (look (hi j) p)).v := by
  let a := hi i
  let b := hi j
  have ha := (word_at_is_word z x a).1
  have hb := (word_at_is_word z x b).1
  constructor
  · intro e
    obtain ⟨m,n,w⟩ := payload_readback raw ha hb e
    refine ⟨m,n,fun p hp => ?_⟩
    exact (bit_word_inputs z x a p hp).symm.trans
      ((congrArg (fun v => read M v p.v) w).trans (bit_word_inputs z x b p (n ▸ hp)))
  · rintro ⟨m,n,agree⟩
    have hb' : Word (lo a) (wordAt z x b) := n.symm ▸ hb
    have e : wordAt z x a = wordAt z x b := by
      apply IU311Internal.On.ext ha.1 hb'.1
      intro p hp
      let k : N M := ⟨p,IU311Internal.bounded_nat (lo a) p hp⟩
      change read M (wordAt z x a) k.v = read M (wordAt z x b) k.v
      rw [bit_word_inputs z x a k hp,bit_word_inputs z x b k (n ▸ hp)]
      exact agree k hp
    unfold outputAt
    change payload P (lo i) (lo a) (wordAt z x a) = payload P (lo j) (lo b) (wordAt z x b)
    rw [m,n,e]

def topWord (M : Model.{u}) := tab (0 : N M) (fun _ => (0 : N M))

theorem top_word_rows (P : RawPlan M) {C R : M.obj} (basis : Refined P C R) (x : M.obj) :
    IU4102.row R (topWord M).v x ↔ M.mem x P.X := by
  rw [basis.rows]
  refine ⟨And.left,fun hx => ⟨hx,fun j hj => ?_⟩⟩
  unfold topWord at hj
  rw [lo_tab] at hj
  exact (lt0 _ hj).elim

def ClashTag (i j : N M) := lo i ≠ lo j ∨ lo (hi i) ≠ lo (hi j)

def ClashDummy (i j p : N M) :=
  (look (hi i) p = 0 ∧ look (hi j) p ≠ 0) ∨
    (look (hi i) p ≠ 0 ∧ look (hi j) p = 0)

def InlinePayloadViolation (P : RawPlan M) (z : M.obj) (ij b : N M) :=
  let i := lo ij
  let j := hi ij
  (b = topWord M ∧ (ClashTag i j ∨ ∃ p : N M, p < lo (hi i) ∧ ClashDummy i j p)) ∨
  ∃ p : N M, p < lo (hi i) ∧ look (hi i) p ≠ 0 ∧ look (hi j) p ≠ 0 ∧
    readsViolation P z (cp (pred (look (hi i) p)) (pred (look (hi j) p))) b

theorem payload_violation_code (P : RawPlan M) (z : M.obj) {ij b : Γ → N M}
    (di : Num A ij) (db : Num A b) :
    D A (fun t => InlinePayloadViolation P z (ij t) (b t)) := by
  have i := di.lo
  have j := di.hi
  apply D.or
  · apply D.and (db.eq (Num.const _))
    apply D.or ((i.lo.eq j.lo).neg.or (i.hi.lo.eq j.hi.lo).neg)
    apply D.exN
    let p := Num.norm (V.last A)
    let l := i.hi.up.look p
    let r := j.hi.up.look p
    exact (p.lt i.hi.lo.up).and
      (((l.eq (Num.const 0)).and (r.eq (Num.const 0)).neg).or
       ((l.eq (Num.const 0)).neg.and (r.eq (Num.const 0))))
  · apply D.exN
    let p := Num.norm (V.last A)
    let l := i.hi.up.look p
    let r := j.hi.up.look p
    exact (p.lt i.hi.lo.up).and (((l.eq (Num.const 0)).neg).and
      (((r.eq (Num.const 0)).neg).and (reads_violation_code P z (l.pred.cp r.pred) db.up)))

theorem actual_payload_mismatch (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X)
    (raw : IU311Internal.Raw M P₀ K) (i j : N M) :
    (∃ b : N M, InlinePayloadViolation P z (cp i j) b ∧ IU4102.row R b.v x) ↔
      outputAt P₀ z x i ≠ outputAt P₀ z x j := by
  have same := payload_equal_exact raw z x i j
  constructor
  · rintro ⟨b,d,row⟩ e
    obtain ⟨m,n,words⟩ := same.mp e
    unfold InlinePayloadViolation at d
    simp only [lo_cp,hi_cp] at d
    rcases d with ⟨_,(tag|⟨p,pl,dt⟩)⟩|⟨p,pl,dl,dr,dif⟩
    · exact tag.elim (fun h => h m) (fun h => h n)
    · obtain u|⟨l,r,_⟩ := (name_at_compare z x _ _).mp (words p pl)
      · exact dt.elim (fun h => h.2 u.2) (fun h => h.1 u.1)
      · exact dt.elim (fun h => l h.1) (fun h => r h.2)
    · have m := (pair_violation_rows P basis za zv hx _ _).mp ⟨b,dif,row⟩
      obtain ⟨e,_⟩|⟨_,_,e⟩ := (name_at_compare z x _ _).mp (words p pl)
      · exact dl e
      · exact m e
  · intro neq
    have top := (top_word_rows P basis x).mpr hx
    by_cases tags : ClashTag i j
    · refine ⟨topWord M,?_,top⟩
      unfold InlinePayloadViolation
      simp only [lo_cp,hi_cp]
      exact .inl ⟨True.intro,.inl tags⟩
    · have a : lo i = lo j := Classical.byContradiction fun ne => tags (.inl ne)
      have b : lo (hi i) = lo (hi j) := Classical.byContradiction fun ne => tags (.inr ne)
      have h : ∃ p : N M, p < lo (hi i) ∧
          (nameAt z x (look (hi i) p)).v ≠ (nameAt z x (look (hi j) p)).v :=
        Classical.byContradiction fun e => neq (same.mpr ⟨a,b,fun p hp =>
          Classical.byContradiction (fun d => e ⟨p,hp,d⟩)⟩)
      obtain ⟨p,pl,e⟩ := h
      let l := look (hi i) p
      let r := look (hi j) p
      by_cases ll : l = 0 <;> by_cases rr : r = 0
      · exact (e ((name_at_compare z x l r).mpr (.inl ⟨ll,rr⟩))).elim
      · refine ⟨topWord M,?_,top⟩
        unfold InlinePayloadViolation
        simp only [lo_cp,hi_cp]
        exact .inl ⟨True.intro,.inr ⟨p,pl,.inl ⟨ll,rr⟩⟩⟩
      · refine ⟨topWord M,?_,top⟩
        unfold InlinePayloadViolation
        simp only [lo_cp,hi_cp]
        exact .inl ⟨True.intro,.inr ⟨p,pl,.inr ⟨ll,rr⟩⟩⟩
      · have ne : rawName z x (pred l) ≠ rawName z x (pred r) :=
          fun h => e ((name_at_compare z x l r).mpr (.inr ⟨ll,rr,h⟩))
        obtain ⟨w,ee,ww⟩ := (pair_violation_rows P basis za zv hx _ _).mpr ne
        refine ⟨w,?_,ww⟩
        unfold InlinePayloadViolation
        simp only [lo_cp,hi_cp]
        exact .inr ⟨p,pl,ll,rr,ee⟩

/-- One actual fixed Borel matrix reads equality of every pair of
    bottom record payloads, on the original signed raw basis. This
    additionally eliminates an arbitrary supplied pool equality test. -/
theorem actual_bottom_payload_equality_circuit (P : RawPlan M) {C R z P₀ K : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (raw : IU311Internal.Raw M P₀ K) :
    ∃ L, IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega M.empty ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R M.empty L x t ∧
        ∀ i j : N M, M.mem (cp i j).v t ↔ outputAt P₀ z x i = outputAt P₀ z x j := by
  obtain ⟨L,ml,wf,go⟩ := actual_negated_union_circuit R
    (InlinePayloadViolation P z) (payload_violation_code P z)
  refine ⟨L,ml,wf,fun x hx => ?_⟩
  obtain ⟨t,ev,rd⟩ := go x
  exact ⟨t,ev,fun i j => (rd (cp i j)).trans (not_congr
    (actual_payload_mismatch P basis za zv hx raw i j) |>.trans
      ⟨Classical.byContradiction,fun h ne => ne h⟩)⟩

end IU4101RawNameCircuit
