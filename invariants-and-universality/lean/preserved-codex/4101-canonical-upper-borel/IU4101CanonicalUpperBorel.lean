import IU4101TwoSortStageBorel
import IU4101NumericBorelTrace

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel
open IU4101NumericBorelTrace IU4101TwoSortStageBorel IU4101TwoSortRun IU4101TwoSortFamily
open IU4101InternalEnumeration IU4101FirstSuccessorRecords IU4101CircuitExtension Classical
noncomputable section
namespace IU4101CanonicalUpperBorel
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {R X : M.obj}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Choice (P : N M → Prop) (j : N M) :=
  TraceP.Least P j ∨ (j = 0 ∧ ¬ ∃ k, P k)

theorem choice_iff {P : N M → Prop} (d : IU823FO.D (base M) (fun a => P (asN M a))) (j : N M) :
    Choice P j ↔ j = pick 0 (TraceP.Least P) := by
  by_cases h : ∃ j, P j
  · obtain ⟨i,l⟩ := TraceP.least_exists d h
    have unique (j : N M) (k : TraceP.Least P j) : j = i :=
      anti (TraceP.Least.le k l.1) (TraceP.Least.le l k.1)
    rw [pick_spec l unique]
    exact ⟨fun t => t.elim (fun l => unique j l) (fun r => (r.2 h).elim),
      fun e => .inl (e.symm ▸ l)⟩
  · have none : ¬ ∃ i, TraceP.Least P i ∧ ∀ j, TraceP.Least P j → j = i :=
      fun ⟨i,l,_⟩ => h ⟨i,l.1⟩
    rw [pick,dite_eq_right none]
    exact ⟨fun t => t.elim (fun l => (h ⟨j,l.1⟩).elim) And.left,fun e => .inr ⟨e,h⟩⟩

theorem actual_choice (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    {F : M.obj → N M → Prop} (h : Presented R P.X F) :
    Presented R P.X (fun x q => Choice (fun a => F x (cp (lo q) a)) (hi q)) := by
  let same (q j : N M) := lo q = lo j
  have absent := h.no_witness (Rel:=same) (fun a b => a.lo.eq b.lo)
  have isZero := Presented.static P basis (B:=fun q => hi q = 0) (fun d => d.hi.eq (Num.const 0))
  refine ((least h).or (isZero.and absent)).congr (fun x _ q => ?_)
  refine or_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_))
  constructor
  · rintro ⟨j,eq,h⟩
    refine ⟨hi j,?_⟩
    change F x (cp (lo q) (hi j))
    rwa [show lo q = lo j from eq,IU4101DenseMixed.pair_split]
  · rintro ⟨j,h⟩
    exact ⟨cp (lo q) j,lo_cp _ _ |>.symm,h⟩

def blank (M : Model.{u}) : N M := cp 0 (cp (tab 0 (fun _ => 0)) (tab 0 (fun _ => 0)))

theorem actual_record_at_eq (e : Params M) {C : M.obj} (basis : Refined e.P C e.B)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q => recordAt e.z e.s x (lo q) = recordAt e.z e.s x (hi q)) := by
  obtain ⟨eq,valid⟩ := upper_equality_and_valid e basis za sa zv one
  have a := valid.pull (f:=lo) (fun d => d.lo)
  have b := valid.pull (f:=hi) (fun d => d.hi)
  have aa := eq.pull (f:=fun q => cp (lo q) (blank M)) (fun d => d.lo.cp (Num.const _))
  have bb := eq.pull (f:=fun q => cp (blank M) (hi q)) (fun d => (Num.const _).cp d.hi)
  refine (((a.and b).and eq).or (((a.and b.neg).and aa).or
    (((a.neg.and b).and bb).or (a.neg.and b.neg)))).congr (fun x _ q => ?_)
  by_cases l : Valid e.z e.s x (lo q) <;> by_cases r : Valid e.z e.s x (hi q) <;>
    simp [l,r,recordAt,blank]

def EarlierQuery (q j : N M) := lo j < q ∧ hi j = q

theorem actual_first (e : Params M) {C : M.obj} (basis : Refined e.P C e.B)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q => First e.z e.s x q) := by
  refine ((actual_record_at_eq e basis za sa zv one).no_witness (Rel:=EarlierQuery)
    (fun a b => (b.lo.lt a).and (b.hi.eq a))).congr (fun x _ q => ?_)
  constructor
  · intro no j jh eq
    exact no ⟨cp j q,by simp [EarlierQuery,jh],by simpa using eq⟩
  · rintro h ⟨j,⟨lt,rfl⟩,r⟩
    exact h _ lt r

def AtLeastFirst (e : Params M) (i j : N M) := i ≤ j ∧ First e.z e.s e.x j

def chooseFirst (e : Params M) (i : N M) := pick 0 (TraceP.Least (AtLeastFirst e i))

theorem at_least_code (e : Params M) {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    IU823FO.D A (fun x => AtLeastFirst e (i x) (j x)) :=
  (di.le dj).and (first_code (V.const e.z) (V.const e.s) (V.const e.x) dj)

theorem choose_first_code (e : Params M) {i : Γ → N M} (di : Num A i) :
    Num A (fun x => chooseFirst e (i x)) := by
  unfold chooseFirst TraceP.Least
  apply Num.pick
  let j := Num.norm (V.last A)
  let k := Num.norm (V.last A.up)
  exact (at_least_code e di.up j).and (IU823FO.D.allN
    ((k.lt j.up).imp (at_least_code e di.up.up k).neg))

theorem choose_graph (e : Params M) {C : M.obj} (basis : Refined e.P C e.B)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q => hi q = chooseFirst (withSource e x) (lo q)) := by
  have b := Presented.static e.P basis (B:=fun q => lo q ≤ hi q) (fun d => d.lo.le d.hi)
  have f := (actual_first e basis za sa zv one).pull (f:=hi) (fun d => d.hi)
  refine (actual_choice e.P basis (b.and f)).congr (fun x _ q => ?_)
  simp only [lo_cp,hi_cp]
  change Choice (AtLeastFirst (withSource e x) (lo q)) (hi q) ↔
    hi q = pick 0 (TraceP.Least (AtLeastFirst (withSource e x) (lo q)))
  exact choice_iff (at_least_code (withSource e x) (Num.const (lo q)) (Num.norm (V.root M))) (hi q)

theorem canonical_iterations (e : Params M) : canonicalTarget e =
    iter (chooseFirst e 0) (fun _ i => chooseFirst e (S i)) := by
  let W := FirstIndices e.z e.s e.x
  let S₀ (i : N M) := pick 0 (IU823FO.Machine.Smallest (fun j : N M => i ≤ j ∧ M.mem j.v W))
  change iter (S₀ 0) (fun _ i => S₀ (S i)) = _
  have real (i : N M) : S₀ i = chooseFirst e i := by
    unfold S₀ chooseFirst
    congr 1
    funext a
    apply propext
    apply and_congr
    · exact and_congr Iff.rfl (first_indices_read _ _ _ _)
    · apply forall_congr'
      intro j
      apply imp_congr_right
      intro _
      exact not_congr (and_congr Iff.rfl (first_indices_read _ _ _ _))
  have fun_eq : (fun (_ : N M) i => S₀ (S i)) = fun _ i => chooseFirst e (S i) := by
    funext k i
    exact real (S i)
  rw [real 0,fun_eq]

/-- The exact existing canonical upper roster, with semantic first
    occurrence and its real model-ω iteration, is uniformly Borel. -/
theorem actual_canonical_target (e : Params M) {C : M.obj} (basis : Refined e.P C e.B)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q => hi q = canonicalTarget (withSource e x) (lo q)) := by
  have b := choose_graph e basis za sa zv one
  have initial := b.pull (f:=fun q => cp 0 (hi q)) (fun d => (Num.const 0).cp d.hi)
  have step := b.pull (f:=fun q => cp (S (lo (hi (hi q)))) (hi (hi (hi q))))
    (fun d => d.hi.hi.lo.s.cp d.hi.hi.hi)
  have t := (trace_projection e.P basis initial step).pull
    (f:=fun q => cp 0 q) (fun d => (Num.const 0).cp d)
  refine t.congr (fun x _ q => ?_)
  simp only [lo_cp,hi_cp]
  rw [canonical_iterations]
  apply trace_correct
  · exact fun di dj => choose_first_code (withSource e x) dj.s
  · intro j
    simp
  · intro i a b
    simp [sequenceIndex]

end IU4101CanonicalUpperBorel
