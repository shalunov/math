import IU4101UniformRawLeaf

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift IU4101NumericBorel
open IU4101CircuitExtension IU4101OrdinalGateCircuit IU4101OrdinalGateFoundation IU4101RawPayload Classical
noncomputable section
namespace IU4101RankLocalNOR
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 26000000
set_option maxRecDepth 11500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def TriCode (V : N M → N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {r s t : Γ → N M}, Num A r → Num A s → Num A t →
    IU823FO.D A (fun x => V (r x) (s x) (t x))

def XTriCode (V : M.obj → N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} {s t : Γ → N M}, IU823FO.V A x → Num A s → Num A t →
    IU823FO.D A (fun a => V (x a) (s a) (t a))

def Prior (P : RawPlan M) (r q : N M) :=
  M.mem (rank P.I (lo q)) (rank P.I r)

theorem prior_code (P : RawPlan M) : NumRel (Prior P) := by
  intro Γ A r q dr dq
  exact (rank_code (V.const P.I) dq.lo).mem (rank_code (V.const P.I) dr)

structure Block (P : RawPlan M) (R : M.obj) (Q : M.obj → N M → Prop) where
  top : N M
  out : N M → N M
  phase : N M → N M
  edges : N M → N M → N M → Prop
  tests : N M → N M → N M → Prop
  calls : N M → N M → N M → Prop
  truth : M.obj → N M → N M → Prop
  outCode : MapCode out
  phaseCode : MapCode phase
  edgeCode : TriCode edges
  testCode : TriCode tests
  callCode : TriCode calls
  truthCode : XTriCode truth
  bounded : ∀ g, phase g < top
  down : ∀ r g d, edges r g d → phase d < phase g
  earlier : ∀ r g q, calls r g q → Prior P r q
  step : ∀ D, M.mem D P.X → ∀ r g, truth D r g ↔
    (¬ ∃ j : N M, tests r g j ∧ IU4102.row R j.v D) ∧
    (¬ ∃ d : N M, edges r g d ∧ truth D r d) ∧
    (¬ ∃ q : N M, calls r g q ∧ Q D q)

variable {P : RawPlan M} {R : M.obj} {Q : M.obj → N M → Prop}

def Denotes (b : Block P R Q) (D : M.obj) (r a : N M) := b.truth D r (b.out a)

def pull (b : Block P R Q) (f : N M → N M) (df : MapCode f) : Block P R Q :=
  { b with
    out := fun x => b.out (f x)
    outCode := fun dx => b.outCode (df dx) }

theorem pull_read (b : Block P R Q) (f : N M → N M) (df : MapCode f) (D : M.obj) (r a : N M) :
    Denotes (pull b f df) D r a ↔ Denotes b D r (f a) := Iff.rfl

def fresh (b : Block P R Q) (rel : N M → N M → N M → Prop) (dc : TriCode rel) : Block P R Q where
  top := S b.top
  out := cp 1
  phase := fun g => if lo g = 0 then b.phase (hi g) else b.top
  edges := fun r g h =>
    (lo g = 0 ∧ lo h = 0 ∧ b.edges r (hi g) (hi h)) ∨
      (lo g ≠ 0 ∧ ∃ a : N M, rel r (hi g) a ∧ h = cp 0 (b.out a))
  tests := fun r g j => lo g = 0 ∧ b.tests r (hi g) j
  calls := fun r g j => lo g = 0 ∧ b.calls r (hi g) j
  truth := fun D r g => if lo g = 0 then b.truth D r (hi g)
    else ¬ ∃ a : N M, rel r (hi g) a ∧ Denotes b D r a
  outCode := fun d => (Num.const 1).cp d
  phaseCode := fun d => Num.cond (d.lo.eq (Num.const 0)) (b.phaseCode d.hi) (Num.const b.top)
  edgeCode := by
    intro Γ A r g h dr dg dh
    refine ((dg.lo.eq (Num.const 0)).and ((dh.lo.eq (Num.const 0)).and (b.edgeCode dr dg.hi dh.hi))).or
      ((dg.lo.eq (Num.const 0)).neg.and ?_)
    apply IU823FO.D.exN
    let a := Num.norm (V.last A)
    exact (dc dr.up dg.up.hi a).and (dh.up.eq ((Num.const 0).cp (b.outCode a)))
  testCode := fun dr dg dj => (dg.lo.eq (Num.const 0)).and (b.testCode dr dg.hi dj)
  callCode := fun dr dg dj => (dg.lo.eq (Num.const 0)).and (b.callCode dr dg.hi dj)
  truthCode := by
    intro Γ A D r g dd dr dg
    have other : IU823FO.D A (fun x => ¬ ∃ a : N M, rel (r x) (hi (g x)) a ∧ Denotes b (D x) (r x) a) := by
      apply IU823FO.D.neg
      apply IU823FO.D.exN
      let a := Num.norm (V.last A)
      exact (dc dr.up dg.up.hi a).and (b.truthCode dd.up dr.up (b.outCode a))
    exact (((dg.lo.eq (Num.const 0)).imp (b.truthCode dd dr dg.hi)).and
      ((dg.lo.eq (Num.const 0)).neg.imp other)).congr (fun x => by
        by_cases q : lo (g x) = 0 <;> simp [q])
  bounded := by
    intro g
    split
    · exact IU823FO.trans (b.bounded _) (next _)
    · exact next _
  down := by
    intro r g h e
    rcases e with ⟨g0,h0,e⟩|⟨g0,a,_,rfl⟩
    · simpa only [g0,h0,ite_eq_left] using b.down _ _ _ e
    · simp only [g0,lo_cp,hi_cp,ite_eq_left]
      exact b.bounded _
  earlier := fun r g q e => b.earlier r (hi g) q e.2
  step := by
    intro D dx r g
    by_cases g0 : lo g = 0
    · simp only [g0,ite_eq_left,true_and,ne_eq,not_true_eq_false,false_and,or_false]
      have eq :
          (∃ h : N M, (lo h = 0 ∧ b.edges r (hi g) (hi h)) ∧
            (if lo h = 0 then b.truth D r (hi h) else
              ¬ ∃ a : N M, rel r (hi h) a ∧ Denotes b D r a)) ↔
          ∃ d : N M, b.edges r (hi g) d ∧ b.truth D r d := by
        constructor
        · rintro ⟨h,⟨h0,e⟩,z⟩
          exact ⟨hi h,e,by simpa only [h0,ite_eq_left] using z⟩
        · rintro ⟨d,e,z⟩
          exact ⟨cp 0 d,by simpa only [lo_cp,hi_cp,ite_eq_left,true_and] using And.intro e z⟩
      rw [eq]
      exact b.step D dx r (hi g)
    · simp only [g0,ite_eq_right,false_and,false_or,exists_false,ne_eq,not_false_eq_true,true_and,and_true]
      apply not_congr
      constructor
      · rintro ⟨a,h,z⟩
        exact ⟨cp 0 (b.out a),⟨a,h,rfl⟩,by simpa only [lo_cp,hi_cp,ite_eq_left,Denotes] using z⟩
      · rintro ⟨g,⟨a,h,rfl⟩,z⟩
        exact ⟨a,h,by simpa only [lo_cp,hi_cp,ite_eq_left,Denotes] using z⟩

theorem fresh_read (b : Block P R Q) (rel : N M → N M → N M → Prop) (dc : TriCode rel)
    (D : M.obj) (r a : N M) :
    Denotes (fresh b rel dc) D r a ↔ ¬ ∃ d : N M, rel r a d ∧ Denotes b D r d := by
  simp [Denotes,fresh,nz]

def notB (b : Block P R Q) := fresh b (fun _ a d => d = a) (fun _ da dd => dd.eq da)

theorem not_read (b : Block P R Q) (D : M.obj) (r a : N M) :
    Denotes (notB b) D r a ↔ ¬ Denotes b D r a := by
  have e : (∃ d : N M, d = a ∧ Denotes b D r d) ↔ Denotes b D r a := by
    constructor
    · rintro ⟨d,rfl,z⟩
      exact z
    · exact fun z => ⟨a,rfl,z⟩
  exact (fresh_read b (fun _ a d => d = a) (fun _ da dd => dd.eq da) D r a).trans (not_congr e)

def existsB (b : Block P R Q) := notB (fresh b (fun _ a d => lo d = a)
  (fun _ da dd => dd.lo.eq da))

theorem exists_read (b : Block P R Q) (D : M.obj) (r a : N M) :
    Denotes (existsB b) D r a ↔ ∃ d : N M, lo d = a ∧ Denotes b D r d :=
  (not_read _ _ _ _).trans ((not_congr (fresh_read b (fun _ a d => lo d = a) (fun _ da dd => dd.lo.eq da) D r a)).trans not_not)

def ceiling (a b : N M) := if a < b then b else a

theorem below_ceiling_left {a b c : N M} (h : c < a) : c < ceiling a b := by
  unfold ceiling
  split
  · rename_i h'
    exact IU823FO.trans h h'
  · exact h

theorem below_ceiling_right {a b c : N M} (h : c < b) : c < ceiling a b := by
  unfold ceiling
  split
  · exact h
  · rename_i f
    rcases (total b a).resolve_right f with e|e
    · exact e ▸ h
    · exact IU823FO.trans h e

def parallel (a b : Block P R Q) : Block P R Q where
  top := ceiling a.top b.top
  out := fun x => if lo x = 0 then cp 0 (a.out (hi x)) else cp 1 (b.out (hi x))
  phase := fun g => if lo g = 0 then a.phase (hi g) else b.phase (hi g)
  edges := fun r g h =>
    (lo g = 0 ∧ lo h = 0 ∧ a.edges r (hi g) (hi h)) ∨
      (lo g ≠ 0 ∧ lo h ≠ 0 ∧ b.edges r (hi g) (hi h))
  tests := fun r g j => (lo g = 0 ∧ a.tests r (hi g) j) ∨ (lo g ≠ 0 ∧ b.tests r (hi g) j)
  calls := fun r g j => (lo g = 0 ∧ a.calls r (hi g) j) ∨ (lo g ≠ 0 ∧ b.calls r (hi g) j)
  truth := fun D r g => if lo g = 0 then a.truth D r (hi g) else b.truth D r (hi g)
  outCode := fun d => Num.cond (d.lo.eq (Num.const 0))
    ((Num.const 0).cp (a.outCode d.hi)) ((Num.const 1).cp (b.outCode d.hi))
  phaseCode := fun d => Num.cond (d.lo.eq (Num.const 0)) (a.phaseCode d.hi) (b.phaseCode d.hi)
  edgeCode := fun dr dg dh =>
    ((dg.lo.eq (Num.const 0)).and ((dh.lo.eq (Num.const 0)).and (a.edgeCode dr dg.hi dh.hi))).or
    ((dg.lo.eq (Num.const 0)).neg.and ((dh.lo.eq (Num.const 0)).neg.and (b.edgeCode dr dg.hi dh.hi)))
  testCode := fun dr dg dj => ((dg.lo.eq (Num.const 0)).and (a.testCode dr dg.hi dj)).or
    ((dg.lo.eq (Num.const 0)).neg.and (b.testCode dr dg.hi dj))
  callCode := fun dr dg dj => ((dg.lo.eq (Num.const 0)).and (a.callCode dr dg.hi dj)).or
    ((dg.lo.eq (Num.const 0)).neg.and (b.callCode dr dg.hi dj))
  truthCode := by
    intro Γ A D r g dd dr dg
    exact (((dg.lo.eq (Num.const 0)).imp (a.truthCode dd dr dg.hi)).and
      ((dg.lo.eq (Num.const 0)).neg.imp (b.truthCode dd dr dg.hi))).congr (fun x => by
        by_cases q : lo (g x) = 0 <;> simp [q])
  bounded := by
    intro g
    split
    · exact below_ceiling_left (a.bounded _)
    · exact below_ceiling_right (b.bounded _)
  down := by
    rintro r g h (⟨g0,h0,e⟩|⟨g0,h0,e⟩)
    · simpa [g0,h0] using a.down _ _ _ e
    · simpa [g0,h0] using b.down _ _ _ e
  earlier := by
    rintro r g q (⟨_,e⟩|⟨_,e⟩)
    · exact a.earlier _ _ _ e
    · exact b.earlier _ _ _ e
  step := by
    intro D dx r g
    by_cases g0 : lo g = 0
    · simp only [g0,ite_eq_left,true_and,ne_eq,not_true_eq_false,false_and,or_false]
      have eq :
          (∃ h : N M, (lo h = 0 ∧ a.edges r (hi g) (hi h)) ∧
            (if lo h = 0 then a.truth D r (hi h) else b.truth D r (hi h))) ↔
          ∃ d : N M, a.edges r (hi g) d ∧ a.truth D r d := by
        constructor
        · rintro ⟨h,⟨h0,e⟩,z⟩
          exact ⟨hi h,e,by simpa [h0] using z⟩
        · rintro ⟨d,e,z⟩
          exact ⟨cp 0 d,by simpa only [lo_cp,hi_cp,ite_eq_left,true_and] using And.intro e z⟩
      rw [eq]
      exact a.step D dx r (hi g)
    · simp only [g0,ite_eq_right,false_and,false_or,ne_eq,not_false_eq_true,true_and]
      have eq :
          (∃ h : N M, (lo h ≠ 0 ∧ b.edges r (hi g) (hi h)) ∧
            (if lo h = 0 then a.truth D r (hi h) else b.truth D r (hi h))) ↔
          ∃ d : N M, b.edges r (hi g) d ∧ b.truth D r d := by
        constructor
        · rintro ⟨h,⟨h0,e⟩,z⟩
          exact ⟨hi h,e,by simpa [h0] using z⟩
        · rintro ⟨d,e,z⟩
          exact ⟨cp 1 d,by simpa [nz] using And.intro e z⟩
      rw [eq]
      exact b.step D dx r (hi g)

theorem parallel_read (a b : Block P R Q) (D : M.obj) (r q : N M) :
    Denotes (parallel a b) D r q ↔
      if lo q = 0 then Denotes a D r (hi q) else Denotes b D r (hi q) := by
  by_cases q0 : lo q = 0 <;> simp [parallel,Denotes,q0,nz]

def norB (a b : Block P R Q) := fresh (parallel a b)
  (fun _ x y => y = cp 0 x ∨ y = cp 1 x)
  (fun _ dx dy => (dy.eq ((Num.const 0).cp dx)).or (dy.eq ((Num.const 1).cp dx)))

theorem nor_read (a b : Block P R Q) (D : M.obj) (r q : N M) :
    Denotes (norB a b) D r q ↔ ¬ (Denotes a D r q ∨ Denotes b D r q) := by
  unfold norB
  refine (fresh_read (parallel a b) (fun _ x y => y = cp 0 x ∨ y = cp 1 x)
    (fun _ dx dy => (dy.eq ((Num.const 0).cp dx)).or (dy.eq ((Num.const 1).cp dx))) D r q).trans
    (not_congr ⟨?_,?_⟩)
  · rintro ⟨_,rfl|rfl,h⟩
    · exact .inl (by simpa using (parallel_read a b D r (cp 0 q)).mp h)
    · exact .inr (by simpa [nz] using (parallel_read a b D r (cp 1 q)).mp h)
  · rintro (h|h)
    · exact ⟨cp 0 q,.inl rfl,(parallel_read a b D r (cp 0 q)).mpr (by simpa using h)⟩
    · exact ⟨cp 1 q,.inr rfl,(parallel_read a b D r (cp 1 q)).mpr (by simpa [nz] using h)⟩

def orB (a b : Block P R Q) := notB (norB a b)
def andB (a b : Block P R Q) := norB (notB a) (notB b)

theorem or_read (a b : Block P R Q) (D : M.obj) (r q : N M) :
    Denotes (orB a b) D r q ↔ Denotes a D r q ∨ Denotes b D r q :=
  (not_read _ _ _ _).trans ((not_congr (nor_read a b D r q)).trans not_not)

theorem and_read (a b : Block P R Q) (D : M.obj) (r q : N M) :
    Denotes (andB a b) D r q ↔ Denotes a D r q ∧ Denotes b D r q := by
  exact (nor_read (notB a) (notB b) D r q).trans ((not_congr
    (or_congr (not_read a D r q) (not_read b D r q))).trans (by simp))

def atom (R : M.obj) (Q : M.obj → N M → Prop) (tests calls : N M → N M → N M → Prop)
    (di : TriCode tests) (dc : TriCode calls) (qcode : TruthRel Q)
    (lower : ∀ r g q, calls r g q → Prior P r q) : Block P R Q where
  top := 1
  out := id
  phase := fun _ => 0
  edges := fun _ _ _ => False
  tests := tests
  calls := calls
  truth := fun D r g => (¬ ∃ j : N M, tests r g j ∧ IU4102.row R j.v D) ∧
    (¬ ∃ q : N M, calls r g q ∧ Q D q)
  outCode := fun d => d
  phaseCode := fun _ => Num.const 0
  edgeCode := fun {_ A _ _ _} _ _ _ => IU823FO.D.no A
  testCode := di
  callCode := dc
  truthCode := by
    intro Γ A D r g dd dr dg
    apply IU823FO.D.and
    · apply IU823FO.D.neg
      apply IU823FO.D.exN
      let j := Num.norm (V.last A)
      exact (di dr.up dg.up j).and (IU4101RawNameCircuit.row_code (V.const R) dd.up j)
    · apply IU823FO.D.neg
      apply IU823FO.D.exN
      let q := Num.norm (V.last A)
      exact (dc dr.up dg.up q).and (qcode dd.up q)
  bounded := fun _ => next 0
  down := fun _ _ _ h => h.elim
  earlier := lower
  step := by intro D dx r g; simp

theorem atom_read (R : M.obj) (Q : M.obj → N M → Prop) (tests calls : N M → N M → N M → Prop)
    (di : TriCode tests) (dc : TriCode calls) (qcode : TruthRel Q)
    (lower : ∀ r g q, calls r g q → Prior P r q) (D : M.obj) (r a : N M) :
    Denotes (atom R Q tests calls di dc qcode lower) D r a ↔
      (¬ ∃ j : N M, tests r a j ∧ IU4102.row R j.v D) ∧
      (¬ ∃ q : N M, calls r a q ∧ Q D q) := Iff.rfl

def noTri : N M → N M → N M → Prop := fun _ _ _ => False

theorem no_tri_code : TriCode (noTri (M:=M)) := fun {_ A _ _ _} _ _ _ => IU823FO.D.no A

def callNot (C : N M → N M → N M → Prop) (c : TriCode C) (qcode : TruthRel Q) : Block P R Q :=
  atom R Q noTri (fun r a q => Prior P r q ∧ C r a q)
    no_tri_code (fun dr da dq => (prior_code P dr dq).and (c dr da dq)) qcode
    (fun _ _ _ h => h.1)

def callSome (C : N M → N M → N M → Prop) (c : TriCode C) (qcode : TruthRel Q) : Block P R Q :=
  notB (callNot C c qcode)

theorem call_some_read (C : N M → N M → N M → Prop) (c : TriCode C) (qcode : TruthRel Q)
    (D : M.obj) (r a : N M) :
    Denotes (callSome C c qcode : Block P R Q) D r a ↔
      ∃ q : N M, (Prior P r q ∧ C r a q) ∧ Q D q := by
  unfold callSome
  refine (not_read _ _ _ _).trans ?_
  change (¬ ((¬ ∃ j : N M, noTri r a j ∧ IU4102.row R j.v D) ∧
    (¬ ∃ q : N M, (Prior P r q ∧ C r a q) ∧ Q D q))) ↔ _
  simp only [noTri,false_and,exists_false,not_false_eq_true,true_and,not_not]

def staticB (S : N M → N M → Prop) (c : NumRel S) (qcode : TruthRel Q) : Block P R Q :=
  atom R Q (fun r a w => ¬ S r a ∧ w = IU4101RawNameCircuit.topWord M) noTri
    (fun dr da dw => (c dr da).neg.and (dw.eq (Num.const (IU4101RawNameCircuit.topWord M))))
    no_tri_code qcode (fun _ _ _ h => h.elim)

theorem static_read {C : M.obj} (basis : Refined P C R)
    (S : N M → N M → Prop) (c : NumRel S) (qcode : TruthRel Q) (D : M.obj)
    (dx : M.mem D P.X) (r a : N M) :
    Denotes (staticB S c qcode : Block P R Q) D r a ↔ S r a := by
  change ((¬ ∃ w : N M, (¬ S r a ∧ w = IU4101RawNameCircuit.topWord M) ∧
    IU4102.row R w.v D) ∧ (¬ ∃ q : N M, noTri r a q ∧ Q D q)) ↔ _
  simp only [noTri,false_and,exists_false,not_false_eq_true,and_true]
  have h := (IU4101RawNameCircuit.top_word_rows P basis D).mpr dx
  constructor
  · intro z
    exact Classical.byContradiction (fun f => z ⟨_,⟨f,rfl⟩,h⟩)
  · exact fun z ⟨_,⟨f,_⟩,_⟩ => f z

def globalOut (b : Block P R Q) (q : N M) := cp (lo q) (b.out (hi q))

theorem global_out_code (b : Block P R Q) : MapCode (globalOut b) :=
  fun d => d.lo.cp (b.outCode d.hi)

theorem global_out_read (b : Block P R Q) (D : M.obj) (q : N M) :
    b.truth D (lo (globalOut b q)) (hi (globalOut b q)) ↔ Denotes b D (lo q) (hi q) := by
  simp only [globalOut,lo_cp,hi_cp,Denotes]

def globalEdges (b : Block P R Q) (g j : N M) :=
  (∃ d : N M, b.edges (lo g) (hi g) d ∧ j = cp (lo g) d) ∨
    ∃ q : N M, b.calls (lo g) (hi g) q ∧ j = globalOut b q

theorem global_edges_code (b : Block P R Q) : NumRel (globalEdges b) := by
  intro Γ A g j dg dj
  apply IU823FO.D.or
  · apply IU823FO.D.exN
    let d := Num.norm (V.last A)
    exact (b.edgeCode dg.lo.up dg.hi.up d).and (dj.up.eq (dg.lo.up.cp d))
  · apply IU823FO.D.exN
    let q := Num.norm (V.last A)
    exact (b.callCode dg.lo.up dg.hi.up q).and (dj.up.eq (global_out_code b q))

theorem rank_bound (P : RawPlan M) (r : N M) :
    M.mem (rank P.I r) (IU311Internal.plusSet M P.a (M.pair M.empty M.empty)) := by
  unfold rank pick
  split
  · rename_i yes
    have ir := (val_iff _ _ _).mpr yes.choose_spec.1
    have ra := (IU4103.typed P.index ir).1
    exact (M.union_spec _ _).mpr ⟨P.a,(M.pair_spec _ _ _).mpr (.inl rfl),ra⟩
  · exact (M.union_spec _ _).mpr ⟨M.pair M.empty M.empty,
      (M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

/-- Close every remote occurrence of the semantic predicate at the
    matching root gate of its own earlier rank. The resulting one
    founded matrix is global; no rankwise family is stitched externally. -/
theorem close (b : Block P R Q)
    (dock : ∀ D, M.mem D P.X → ∀ q : N M, Denotes b D (lo q) (hi q) ↔ Q D q) :
    Presented R P.X Q := by
  let r (g : N M) := rank P.I (lo g)
  let phase (g : N M) := b.phase (hi g)
  let U (D : M.obj) (g : N M) := b.truth D (lo g) (hi g)
  have desc (g j : N M) (e : globalEdges b g j) : M.mem (r j) (r g) ∨ (r j = r g ∧ phase j < phase g) := by
    rcases e with ⟨d,h,rfl⟩|⟨q,h,rfl⟩
    · exact .inr (by simpa only [r,phase,lo_cp,hi_cp,true_and] using b.down _ _ _ h)
    · exact .inl (by simpa only [r,Prior,globalOut,lo_cp] using b.earlier _ _ _ h)
  have z : Presented R P.X U := IU4101OrdinalGateCircuit.compile
    (globalEdges b) (fun g j => b.tests (lo g) (hi g) j)
    (global_edges_code b) (fun dg dj => b.testCode dg.lo dg.hi dj)
    (IU311Internal.plusSet M P.a (M.pair M.empty M.empty)) r phase
    (fun dg => rank_code (V.const P.I) dg.lo) (fun dg => b.phaseCode dg.hi)
    (fun g => rank_bound P (lo g)) desc U (fun dD dg => b.truthCode dD dg.lo dg.hi) (by
      intro D dx g
      refine (b.step D dx (lo g) (hi g)).trans (and_congr Iff.rfl ?_)
      constructor
      · rintro ⟨loc,remote⟩ ⟨j,⟨d,e,rfl⟩|⟨q,e,rfl⟩,t⟩
        · exact loc ⟨d,e,by simpa only [U,lo_cp,hi_cp] using t⟩
        · exact remote ⟨q,e,(dock D dx q).mp ((global_out_read b D q).mp t)⟩
      · intro bad
        constructor
        · rintro ⟨d,e,t⟩
          exact bad ⟨cp (lo g) d,.inl ⟨d,e,rfl⟩,by simpa only [U,lo_cp,hi_cp] using t⟩
        · rintro ⟨q,e,t⟩
          exact bad ⟨globalOut b q,.inr ⟨q,e,rfl⟩,(global_out_read b D q).mpr ((dock D dx q).mpr t)⟩)
  exact (z.pull (global_out_code b)).congr (fun D dx q =>
    (global_out_read b D q).trans (dock D dx q))

end IU4101RankLocalNOR
