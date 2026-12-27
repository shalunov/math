import IU4101SymbolEqualityCircuit
import IU4101TwoSortSemantics

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift IU4101DenseMixed
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101BottomRecords
open IU4101CircuitExtension IU4101SymbolEqualityCircuit IU4101RawNameCircuit Classical
open IU4101SuccessorCircuit (t2 t3 t4)
noncomputable section
namespace IU4101PackedEquality
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def markerName (n : N M) := S (cp 0 n)
def main (r : N M) := lo (hi r)
def triples (r : N M) := hi (hi r)
def tw (r j : N M) := hi (hi (look (triples r) j))
def tk (r j : N M) := markerName (lo (look (triples r) j))
def tn (r j : N M) := lo (hi (look (triples r) j))

theorem symbol_marker (z s x : M.obj) (i : N M) :
    symbolAt z s x (markerName i) = markerSymbol (nameAt z x i).v := by
  simp [symbolAt,markerName,sn,pred_s,lo_cp,hi_cp]

theorem marker_eq (z s x : M.obj) (a b : N M) :
    symbolAt z s x (markerName a) = symbolAt z s x (markerName b) ↔
      (nameAt z x a).v = (nameAt z x b).v := by
  rw [symbol_marker,symbol_marker]
  exact ⟨fun h => (op_inj h).2,congrArg markerSymbol⟩

theorem word_eq (z s x : M.obj) (a b : N M) :
    upperWord z s x a = upperWord z s x b ↔ lo a = lo b ∧
      ∀ j : N M, j < lo a → symbolAt z s x (look a j) = symbolAt z s x (look b j) := by
  have p := upper_word_spec z s x a
  have q := upper_word_spec z s x b
  constructor
  · intro e
    have l := N.ext (IU4101TwoSortSemantics.domain_unique (e ▸ p.1.1) q.1.1)
    refine ⟨l,fun j jh => ?_⟩
    have ee := congrArg (fun u => read M u j.v) e
    rw [p.2 _ jh,q.2 _ (l ▸ jh),asN_v] at ee
    exact ee
  · rintro ⟨l,eq⟩
    apply IU311Internal.On.ext p.1.1 (l.symm ▸ q.1.1)
    intro j ji
    let k : N M := ⟨j,IU311Internal.bounded_nat (lo a) j ji⟩
    have hk : asN M j = k := asN_v k
    rw [p.2 _ ji,q.2 _ (l ▸ ji),hk]
    exact eq k ji

theorem triple_eq (z s x : M.obj) (a b : N M) :
    tripleAt z s x a = tripleAt z s x b ↔
      symbolAt z s x (markerName (lo a)) = symbolAt z s x (markerName (lo b)) ∧
        lo (hi a) = lo (hi b) ∧
        lo (hi (hi a)) = lo (hi (hi b)) ∧
        ∀ j : N M, j < lo (hi (hi a)) →
          symbolAt z s x (look (hi (hi a)) j) = symbolAt z s x (look (hi (hi b)) j) := by
  rw [marker_eq,← word_eq]
  unfold tripleAt
  constructor
  · intro e
    obtain ⟨k,r⟩ := op_inj e
    exact ⟨k,N.ext (op_inj r).1,(op_inj r).2⟩
  · rintro ⟨k,n,w⟩
    rw [k,n,w]

theorem triple_word_eq (z s x : M.obj) (a b : N M) :
    tripleWord z s x a = tripleWord z s x b ↔ lo a = lo b ∧
      ∀ j : N M, j < lo a → tripleAt z s x (look a j) = tripleAt z s x (look b j) := by
  have p := triple_word_spec z s x a
  have q := triple_word_spec z s x b
  constructor
  · intro e
    have l := N.ext (IU4101TwoSortSemantics.domain_unique (e ▸ p.1.1) q.1.1)
    refine ⟨l,fun j jh => ?_⟩
    have ee := congrArg (fun u => read M u j.v) e
    rw [p.2 _ jh,q.2 _ (l ▸ jh),asN_v] at ee
    exact ee
  · rintro ⟨l,eq⟩
    apply IU311Internal.On.ext p.1.1 (l.symm ▸ q.1.1)
    intro j ji
    let k : N M := ⟨j,IU311Internal.bounded_nat (lo a) j ji⟩
    have hk : asN M j = k := asN_v k
    rw [p.2 _ ji,q.2 _ (l ▸ ji),hk]
    exact eq k ji

def Shape (a b : N M) :=
  lo a = lo b ∧ lo (main a) = lo (main b) ∧ lo (triples a) = lo (triples b) ∧
  ∀ j : N M, j < lo (triples a) → tn a j = tn b j ∧ lo (tw a j) = lo (tw b j)

def Readings (F : N M → N M → Prop) (a b : N M) :=
  (∀ j : N M, j < lo (main a) → F (look (main a) j) (look (main b) j)) ∧
  ∀ j : N M, j < lo (triples a) →
    F (tk a j) (tk b j) ∧ ∀ k : N M, k < lo (tw a j) → F (look (tw a j) k) (look (tw b j) k)

theorem packed_eq (z s x : M.obj) (a b : N M) :
    packedRecord z s x a = packedRecord z s x b ↔
      Shape a b ∧ Readings (fun i j => symbolAt z s x i = symbolAt z s x j) a b := by
  have old : packedRecord z s x a = packedRecord z s x b ↔
      lo a = lo b ∧ upperWord z s x (main a) = upperWord z s x (main b) ∧
        tripleWord z s x (triples a) = tripleWord z s x (triples b) := by
    constructor
    · intro e
      obtain ⟨l,w⟩ := op_inj e
      exact ⟨N.ext l,(op_inj w).1,(op_inj w).2⟩
    · rintro ⟨l,w,t⟩
      unfold packedRecord
      change M.ordered (lo a).v (M.ordered (upperWord z s x (main a)) (tripleWord z s x (triples a))) =
        M.ordered (lo b).v (M.ordered (upperWord z s x (main b)) (tripleWord z s x (triples b)))
      rw [l,w,t]
  rw [old,word_eq,triple_word_eq]
  constructor
  · rintro ⟨m,⟨nl,rd⟩,⟨tl,t⟩⟩
    refine ⟨⟨m,nl,tl,fun j jh => ?_⟩,⟨rd,fun j jh => ?_⟩⟩
    · have e := (triple_eq z s x _ _).mp (t j jh)
      exact ⟨e.2.1,e.2.2.1⟩
    · have e := (triple_eq z s x _ _).mp (t j jh)
      exact ⟨e.1,e.2.2.2⟩
  · rintro ⟨⟨m,nl,tl,sh⟩,⟨rd,t⟩⟩
    exact ⟨m,⟨nl,rd⟩,tl,fun j jh =>
      (triple_eq z s x _ _).mpr ⟨(t j jh).1,(sh j jh).1,(sh j jh).2,(t j jh).2⟩⟩

theorem valid_iff (z s x : M.obj) (a : N M) :
    IU4101FirstSuccessorRecords.Valid z s x a ↔ ∀ j k : N M, j < lo (triples a) → k < lo (triples a) →
      j ≠ k → symbolAt z s x (tk a j) ≠ symbolAt z s x (tk a k) := by
  unfold IU4101FirstSuccessorRecords.Valid KeyDistinct
  constructor
  · intro h j k jh kh ne eq
    apply ne (h j k jh kh ?_)
    change key (read M (tripleWord z s x (triples a)) j.v) =
      key (read M (tripleWord z s x (triples a)) k.v)
    rw [(triple_word_spec z s x (triples a)).2 _ jh,(triple_word_spec z s x (triples a)).2 _ kh,asN_v,asN_v,key_at,key_at]
    exact (marker_eq z s x _ _).mp eq
  · intro h j k jh kh eq
    exact Classical.byContradiction (fun ne => h j k jh kh ne (by
      apply (marker_eq z s x _ _).mpr
      change key (read M (tripleWord z s x (triples a)) j.v) =
        key (read M (tripleWord z s x (triples a)) k.v) at eq
      rwa [(triple_word_spec z s x (triples a)).2 _ jh,(triple_word_spec z s x (triples a)).2 _ kh,asN_v,asN_v,key_at,key_at] at eq))

def neqSymbol (i j : N M) := cp 1 (cp i j)
def eqRecord (a b : N M) := cp (t2 M) (cp a b)
def validRecord (a : N M) := cp (t3 M) a
def hit (t : M.obj) (i j : N M) := M.mem (symbolEq i j).v t

def NewEdges (g d : N M) :=
  let a := lo (hi g)
  let b := hi (hi g)
  (lo g = 1 ∧ d = old (symbolEq a b)) ∨
  (lo g = t2 M ∧
    ((∃ j : N M, j < lo (main a) ∧ d = neqSymbol (look (main a) j) (look (main b) j)) ∨
      ∃ j : N M, j < lo (triples a) ∧
        (d = neqSymbol (tk a j) (tk b j) ∨
          ∃ k : N M, k < lo (tw a j) ∧ d = neqSymbol (look (tw a j) k) (look (tw b j) k)))) ∨
  (lo g = t3 M ∧ ∃ j k : N M, j < lo (triples (hi g)) ∧ k < lo (triples (hi g)) ∧ j ≠ k ∧
    d = old (symbolEq (tk (hi g) j) (tk (hi g) k)))

def NewInputs (g w : N M) := lo g = t2 M ∧ ¬ Shape (lo (hi g)) (hi (hi g)) ∧ w = topWord M

def NewTruth (t : M.obj) (g : N M) :=
  let a := lo (hi g)
  let b := hi (hi g)
  (lo g = 1 → ¬ hit t a b) ∧
  (lo g = t2 M → Shape a b ∧ Readings (hit t) a b) ∧
  (lo g = t3 M → ∀ j k : N M, j < lo (triples (hi g)) → k < lo (triples (hi g)) → j ≠ k →
    ¬ hit t (tk (hi g) j) (tk (hi g) k))

theorem tk_code {p j : Γ → N M} (dp : Num A p) (dj : Num A j) :
    Num A (fun t => tk (p t) (j t)) :=
  ((Num.const 0).cp ((dp.hi.hi.look dj).lo)).s

theorem tw_code {p j : Γ → N M} (dp : Num A p) (dj : Num A j) :
    Num A (fun t => tw (p t) (j t)) := (dp.hi.hi.look dj).hi.hi

theorem tn_code {p j : Γ → N M} (dp : Num A p) (dj : Num A j) :
    Num A (fun t => tn (p t) (j t)) := (dp.hi.hi.look dj).hi.lo

theorem shape_code {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun t => Shape (a t) (b t)) := by
  refine (da.lo.eq db.lo).and ((da.hi.lo.lo.eq db.hi.lo.lo).and
    ((da.hi.hi.lo.eq db.hi.hi.lo).and ?_))
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (j.lt da.up.hi.hi.lo).imp (((tn_code da.up j).eq (tn_code db.up j)).and
    ((tw_code da.up j).lo.eq (tw_code db.up j).lo))

theorem hit_code {t : Γ → M.obj} {a b : Γ → N M} (dt : V A t) (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun x => hit (t x) (a x) (b x)) :=
  (((Num.const (t4 M)).cp (da.cp db)).v.mem dt)

theorem readings_code {t : Γ → M.obj} {a b : Γ → N M}
    (dt : V A t) (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun x => Readings (hit (t x)) (a x) (b x)) := by
  apply IU823FO.D.and
  · apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    exact (j.lt da.up.hi.lo.lo).imp (hit_code dt.up (da.up.hi.lo.look j) (db.up.hi.lo.look j))
  · apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    refine (j.lt da.up.hi.hi.lo).imp ((hit_code dt.up (tk_code da.up j) (tk_code db.up j)).and ?_)
    apply IU823FO.D.allN
    let k := Num.norm (V.last A.up)
    let aa := tw_code da.up.up j.up
    let bb := tw_code db.up.up j.up
    exact (k.lt aa.lo).imp (hit_code dt.up.up (aa.look k) (bb.look k))

private theorem neq_code {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    Num A (fun t => neqSymbol (a t) (b t)) := (Num.const 1).cp (da.cp db)

theorem new_edges_code : NumRel (M:=M) NewEdges := by
  intro Γ A g d dg dd
  let a := dg.hi.lo
  let b := dg.hi.hi
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const 1)).and (dd.eq ((Num.const 0).cp ((Num.const (t4 M)).cp (a.cp b))))
  apply IU823FO.D.or
  · apply IU823FO.D.and (dg.lo.eq (Num.const (t2 M)))
    apply IU823FO.D.or
    · apply IU823FO.D.exN
      let j := Num.norm (V.last A)
      exact (j.lt a.up.hi.lo.lo).and (dd.up.eq (neq_code (a.up.hi.lo.look j) (b.up.hi.lo.look j)))
    · apply IU823FO.D.exN
      let j := Num.norm (V.last A)
      refine (j.lt a.up.hi.hi.lo).and ((dd.up.eq (neq_code (tk_code a.up j) (tk_code b.up j))).or ?_)
      apply IU823FO.D.exN
      let k := Num.norm (V.last A.up)
      let aa := tw_code a.up.up j.up
      let bb := tw_code b.up.up j.up
      exact (k.lt aa.lo).and (dd.up.up.eq (neq_code (aa.look k) (bb.look k)))
  apply IU823FO.D.and (dg.lo.eq (Num.const (t3 M)))
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  let aa := dg.up.up.hi
  exact (j.lt aa.hi.hi.lo).and ((k.lt aa.hi.hi.lo).and ((j.eq k).neg.and
    (dd.up.up.eq ((Num.const 0).cp ((Num.const (t4 M)).cp ((tk_code aa j).cp (tk_code aa k)))))))

theorem new_inputs_code : NumRel (M:=M) NewInputs := by
  intro Γ A g w dg dw
  exact (dg.lo.eq (Num.const (t2 M))).and ((shape_code dg.hi.lo dg.hi.hi).neg.and (dw.eq (Num.const (topWord M))))

theorem new_truth_code : TruthRel (M:=M) NewTruth := by
  intro Γ A t g dt dg
  let a := dg.hi.lo
  let b := dg.hi.hi
  refine ((dg.lo.eq (Num.const 1)).imp (hit_code dt a b).neg).and
    (((dg.lo.eq (Num.const (t2 M))).imp ((shape_code a b).and (readings_code dt a b))).and ?_)
  apply IU823FO.D.imp (dg.lo.eq (Num.const (t3 M)))
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  let aa := dg.up.up.hi
  exact (j.lt aa.hi.hi.lo).imp ((k.lt aa.hi.hi.lo).imp ((j.eq k).neg.imp
    (hit_code dt.up.up (tk_code aa j) (tk_code aa k)).neg))

theorem edges_down (g d : N M) (h : NewEdges g d) : lo d < lo g := by
  have h01 : (0 : N M) < 1 := next _
  have h12 : (1 : N M) < t2 M := next _
  have h23 : t2 M < t3 M := next _
  rcases h with ⟨e,rfl⟩|⟨e,⟨j,_,rfl⟩|⟨j,_,rfl|⟨k,_,rfl⟩⟩⟩|⟨e,j,k,_,_,_,rfl⟩
  · simpa only [old,lo_cp,e] using h01
  · simpa only [neqSymbol,lo_cp,e] using h12
  · simpa only [neqSymbol,lo_cp,e] using h12
  · simpa only [neqSymbol,lo_cp,e] using h12
  · simpa only [old,lo_cp,e] using IU823FO.trans h01 (IU823FO.trans h12 h23)

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem neq_read (t : M.obj) (a b : N M) : Truth NewTruth t (neqSymbol a b) ↔ ¬ hit t a b := by
  simp [Truth,NewTruth,neqSymbol,t2,t3]

theorem eq_record_read (t : M.obj) (a b : N M) :
    Truth NewTruth t (eqRecord a b) ↔ Shape a b ∧ Readings (hit t) a b := by
  simp [Truth,NewTruth,eqRecord,t2,t3]

theorem valid_record_read (t : M.obj) (a : N M) :
    Truth NewTruth t (validRecord a) ↔ ∀ j k : N M, j < lo (triples a) → k < lo (triples a) →
      j ≠ k → ¬ hit t (tk a j) (tk a k) := by
  simp [Truth,NewTruth,validRecord,t2,t3]

theorem new_semantics (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R) (xx : M.mem x P.X)
    (E L t : M.obj) (g : N M) (g0 : lo g ≠ 0) :
    NewTruth t g ↔ ¬ TestHit L R x NewInputs g ∧ ¬ EdgeHit E t NewEdges NewTruth g := by
  let a := lo (hi g)
  let b := hi (hi g)
  have ed (d : N M) : Edges E NewEdges g d ↔ NewEdges g d := by simp [Edges,g0]
  have inp (w : N M) : Inputs L NewInputs g w ↔ NewInputs g w := by simp [Inputs,g0]
  have top : IU4102.row R (topWord M).v x := (top_word_rows P basis _).mpr xx
  by_cases h1 : lo g = 1
  · have rt : NewTruth t g ↔ ¬ hit t a b := by
      simp [NewTruth,a,b,h1,t2,t3]
    have ni : ¬ TestHit L R x NewInputs g := by
      rintro ⟨w,i,_⟩
      have e := (inp w).mp i
      simp [NewInputs,h1,t2] at e
    have ee : EdgeHit E t NewEdges NewTruth g ↔ hit t a b := by
      constructor
      · rintro ⟨d,dg,dv⟩
        have e : d = old (symbolEq a b) := by
          simpa [NewEdges,a,b,h1,t2,t3] using (ed d).mp dg
        exact (old_read _ _ _).mp (e ▸ dv)
      · intro h
        exact ⟨_,(ed _).mpr (.inl ⟨h1,rfl⟩),(old_read _ _ _).mpr h⟩
    rw [and_iff_right ni,ee,rt]
  by_cases h2 : lo g = t2 M
  · have rt : NewTruth t g ↔ Shape a b ∧ Readings (hit t) a b := by
      simp [NewTruth,a,b,h2,t2,t3]
    have ni : TestHit L R x NewInputs g ↔ ¬ Shape a b := by
      constructor
      · rintro ⟨w,i,_⟩
        exact ((inp w).mp i).2.1
      · intro s
        exact ⟨_,(inp _).mpr ⟨h2,s,rfl⟩,top⟩
    have children (d : N M) : NewEdges g d ↔
        (∃ j : N M, j < lo (main a) ∧ d = neqSymbol (look (main a) j) (look (main b) j)) ∨
          ∃ j : N M, j < lo (triples a) ∧
            (d = neqSymbol (tk a j) (tk b j) ∨
              ∃ k : N M, k < lo (tw a j) ∧ d = neqSymbol (look (tw a j) k) (look (tw b j) k)) := by
      simp [NewEdges,a,b,h2,t2,t3]
    have ee : (¬ EdgeHit E t NewEdges NewTruth g) ↔ Readings (hit t) a b := by
      constructor
      · intro h
        refine ⟨fun j jh => ?_,fun j jh => ⟨?_,fun k kh => ?_⟩⟩
        · exact Classical.byContradiction (fun e => h
            ⟨_,(ed _).mpr ((children _).mpr (.inl ⟨j,jh,rfl⟩)),(neq_read _ _ _).mpr e⟩)
        · exact Classical.byContradiction (fun e => h
            ⟨_,(ed _).mpr ((children _).mpr (.inr ⟨j,jh,.inl rfl⟩)),(neq_read _ _ _).mpr e⟩)
        · exact Classical.byContradiction (fun e => h
            ⟨_,(ed _).mpr ((children _).mpr (.inr ⟨j,jh,.inr ⟨k,kh,rfl⟩⟩)),(neq_read _ _ _).mpr e⟩)
      · rintro ⟨a,b⟩ ⟨d,e,r⟩
        rcases (children d).mp ((ed d).mp e) with ⟨j,jh,rfl⟩|⟨j,jh,rfl|⟨k,kh,rfl⟩⟩
        · exact (neq_read _ _ _).mp r (a j jh)
        · exact (neq_read _ _ _).mp r (b j jh).1
        · exact (neq_read _ _ _).mp r ((b j jh).2 k kh)
    rw [rt,ni,ee]
    exact ⟨fun h => ⟨fun e => e h.1,h.2⟩,fun h => ⟨Classical.byContradiction h.1,h.2⟩⟩
  by_cases h3 : lo g = t3 M
  · have rt : NewTruth t g ↔ ∀ j k : N M, j < lo (triples (hi g)) → k < lo (triples (hi g)) →
      j ≠ k → ¬ hit t (tk (hi g) j) (tk (hi g) k) := by
      simp [NewTruth,h3,t2,t3]
    have ni : ¬ TestHit L R x NewInputs g := by
      rintro ⟨w,i,_⟩
      exact h2 ((inp w).mp i).1
    have ch (d : N M) : NewEdges g d ↔ ∃ j k : N M, j < lo (triples (hi g)) ∧ k < lo (triples (hi g)) ∧
        j ≠ k ∧ d = old (symbolEq (tk (hi g) j) (tk (hi g) k)) := by
      simp [NewEdges,h3,t2,t3]
    rw [and_iff_right ni,rt]
    constructor
    · rintro a ⟨d,e,r⟩
      obtain ⟨j,k,jh,kh,ne,rfl⟩ := (ch d).mp ((ed d).mp e)
      exact a j k jh kh ne ((old_read _ _ _).mp r)
    · intro a j k jh kh ne eq
      exact a ⟨_,(ed _).mpr ((ch _).mpr ⟨j,k,jh,kh,ne,rfl⟩),(old_read _ _ _).mpr eq⟩
  · simp [NewTruth,h1,h2,h3]
    constructor
    · rintro ⟨w,i,_⟩
      exact h2 ((inp w).mp i).1
    · rintro ⟨d,e,_⟩
      have a := (ed d).mp e
      simp [NewEdges,h1,h2,h3] at a

/-- One unchanged physical raw test basis, one founded Borel circuit:
    exact equality of concrete packed upper records and exact semantic
    key distinctness even when names repeat at different indices. -/
theorem actual_packed_record_circuit (P : RawPlan M) {C R z s : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (sa : M.mem s P.a) (one : IU4102.succ z s) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        (∀ a b : N M, M.mem (eqRecord a b).v t ↔ packedRecord z s x a = packedRecord z s x b) ∧
        (∀ a : N M, M.mem (validRecord a).v t ↔ IU4101FirstSuccessorRecords.Valid z s x a) := by
  obtain ⟨E,L,me,ml,well,sy⟩ := actual_symbol_equality_circuit P basis za zv sa one
  obtain ⟨E',L',me',ml',well',run⟩ := extend E L me ml well new_edges_code new_inputs_code new_truth_code edges_down
  refine ⟨E',L',me',ml',well',fun x xx => ?_⟩
  obtain ⟨t,ev,h⟩ := sy x xx
  obtain ⟨t',ev',rd⟩ := run R x t ev (new_semantics P basis xx E L t)
  refine ⟨t',ev',fun a b => (rd _).trans ((eq_record_read t a b).trans ?_),
    fun a => (rd _).trans ((valid_record_read t a).trans ?_)⟩
  · rw [packed_eq]
    exact and_congr_right (fun _ => and_congr
      (forall_congr' fun j => imp_congr_right fun _ => h _ _)
      (forall_congr' fun j => imp_congr_right fun _ =>
        and_congr (h _ _) (forall_congr' fun k => imp_congr_right fun _ => h _ _)))
  · rw [valid_iff]
    exact forall_congr' fun j => forall_congr' fun k =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => not_congr (h _ _)

end IU4101PackedEquality
