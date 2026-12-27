import IU4101ThirdPrefixNames
import IU4101TwoSortStageBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101CircuitExtension
open IU4101BottomBoard IU4101FiniteBasis IU4101SignedBasis IU4101TwoSortStage IU4101RectangleRows
open IU4101ThirdPrefixNames IU4101RawNameCircuit IU4101SuccessorCircuit IU4101FirstSuccessorAlphabet Classical
noncomputable section
namespace IU4101ThirdPrefixCircuit
universe u
variable {M : Model.{u}} {C R : M.obj}
set_option maxHeartbeats 26000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def FirstBit (j D : M.obj) (q : N M) :=
  M.mem (hi q).v (read M (read M D j) (lo q).v)

def NegWord (P : RawPlan M) (j : M.obj) (q : N M) :=
  singleWord (negativeCode (coordOf P j (lo q) (hi q) 0))

/-- One actual founded original-basis code for the raw bit of every
    physical successor mask, including the third-prefix rank two. -/
theorem actual_raw_mask_bits (P : RawPlan M) (basis : Refined P C R) {i j : M.obj}
    (ja : M.mem j P.a) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => FirstBit j x q) := by
  let bad (q u : N M) := u = NegWord P j q
  have dbad : NumRel bad := by
    intro Γ A q u dq du
    have c := coord_of_code P j dq.lo dq.hi (Num.const 0)
    exact du.eq ((Num.const (1 : N M)).tab ((c.cp (Num.const 1)).s.up))
  obtain ⟨L,ml,well,ev⟩ := actual_negated_union_circuit R bad dbad
  refine ⟨M.empty,L,id,fun d => d,empty_matrix M,ml,well,fun x xX => ?_⟩
  obtain ⟨t,e,r⟩ := ev x
  refine ⟨t,e,fun q => (r q).trans ?_⟩
  have h₀ : (∃ u : N M, bad q u ∧ IU4102.row R u.v x) ↔ IU4102.row R (NegWord P j q).v x := by
    exact ⟨fun ⟨u,h,e⟩ => h ▸ e,fun h => ⟨_,rfl,h⟩⟩
  have h₁ := (basis.single (coordOf P j (lo q) (hi q) 0) x).2
  have h₂ := oldRow_test P (coord_of_read P ja (lo q) (hi q) 0) x
  rw [h₀]
  unfold NegWord FirstBit
  rw [h₁,and_iff_right xX,h₂,and_iff_right xX,
    rankone_test P ja sj xX,not_not]
  unfold requestBit
  by_cases h : M.mem (hi q).v (read M (read M x j) (lo q).v) <;> simp [h,(nz (M:=M)).symm]

theorem first_value_equality (P : RawPlan M) (basis : Refined P C R)
    {z i : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) :
    Presented R P.X (fun x q => FirstValue z i x (lo q) = FirstValue z i x (hi q)) := by
  obtain ⟨E,L,me,ml,f,g⟩ := IU4101MaskEqualityCircuit.actual_selected_mask_equality_circuit P basis za zv ia si
  refine ⟨E,L,fun q => IU4101MaskEqualityCircuit.equalAt (lo q) (hi q),
    fun d => (Num.const _).cp (d.lo.cp d.hi),me,ml,f,fun x hx => ?_⟩
  obtain ⟨t,e,r⟩ := g x hx
  exact ⟨t,e,fun q => r (lo q) (hi q)⟩

def HitsFirst (z i j D : M.obj) (a k : N M) :=
  M.mem (FirstValue z i D k) (SelectedFirst z i D (read M (read M D j) a.v))

theorem actual_second_mask_membership (P : RawPlan M) (basis : Refined P C R) {z i j : M.obj}
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => HitsFirst z i j x (lo q) (hi q)) := by
  let uc (v : N M) := cp (lo (lo v)) (hi v)
  let ec (v : N M) := cp (hi (lo v)) (hi v)
  have back := (actual_raw_mask_bits P basis ja sj).pull (f:=uc) (fun d => d.lo.lo.cp d.hi)
  have same := (first_value_equality P basis za ia zv si).pull (f:=ec) (fun d => d.lo.hi.cp d.hi)
  refine ((back.and same).exists_where (Rel:=fun a b => a = lo b) (fun a b => a.eq b.lo)).congr
    (fun x _ q => ?_)
  change (∃ b, q = lo b ∧ (FirstBit j x (uc b) ∧
    FirstValue z i x (lo (ec b)) = FirstValue z i x (hi (ec b)))) ↔ HitsFirst z i j x (lo q) (hi q)
  rw [HitsFirst,selected_first_read]
  constructor
  · rintro ⟨b,rfl,hit,eq⟩
    exact ⟨hi b,by simpa only [FirstBit,uc,lo_cp,hi_cp] using hit,by simpa [ec] using eq⟩
  · rintro ⟨b,hit,eq⟩
    refine ⟨cp q b,(lo_cp _ _).symm,?_⟩
    simpa only [FirstBit,uc,ec,lo_cp,hi_cp] using And.intro hit eq

def AllReadsQuery (a w : N M) := a = lo w

/-- A new actual selected-value equality test across the actual rank-two
    masks. It compares sets of lower semantic values, not mask bits or
    finite sampled prefixes, and handles duplicate raw names exactly. -/
theorem actual_second_mask_equality (P : RawPlan M) (basis : Refined P C R) {z i j : M.obj}
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => SelectedFirst z i x (read M (read M x j) (lo q).v) =
      SelectedFirst z i x (read M (read M x j) (hi q).v)) := by
  have mb := actual_second_mask_membership P basis za ia ja zv si sj
  have l := mb.pull (f:=fun u => cp (lo (lo u)) (hi u)) (fun d => d.lo.lo.cp d.hi)
  have r := mb.pull (f:=fun u => cp (hi (lo u)) (hi u)) (fun d => d.lo.hi.cp d.hi)
  have eq := (l.neg.or r).and (r.neg.or l)
  refine (eq.all_where (Rel:=AllReadsQuery) (fun a b => a.eq b.lo)).congr (fun x _ q => ?_)
  constructor
  · intro h
    have k (a : N M) : HitsFirst z i j x (lo q) a ↔ HitsFirst z i j x (hi q) a := by
      have c := h (cp q a) ((lo_cp _ _).symm)
      simp only [lo_cp,hi_cp] at c
      exact ⟨fun ha => c.1.resolve_left (fun n => n ha),fun ha => c.2.resolve_left (fun n => n ha)⟩
    apply M.ext
    intro v
    repeat rw [selected_first_read]
    unfold PicksFirst
    have side {a b : N M} (h : ∀ u, HitsFirst z i j x a u → HitsFirst z i j x b u) :
        (∃ k : N M, M.mem k.v (read M (read M x j) a.v) ∧ v = FirstValue z i x k) →
        ∃ k : N M, M.mem k.v (read M (read M x j) b.v) ∧ v = FirstValue z i x k := by
      rintro ⟨u,mem,rfl⟩
      exact (selected_first_read _ _ _ _ _).mp (h u
        ((selected_first_read _ _ _ _ _).mpr ⟨u,mem,rfl⟩))
    exact ⟨side (fun a => (k a).mp),side (fun a => (k a).mpr)⟩
  · intro h u uq
    have eq' : lo u = q := uq.symm
    clear uq
    simp only [lo_cp,hi_cp,eq']
    have e : HitsFirst z i j x (lo q) (hi u) ↔ HitsFirst z i j x (hi q) (hi u) :=
      iff_of_eq (congrArg (M.mem (FirstValue z i x (hi u))) h)
    exact ⟨or_iff_not_imp_left.mpr (fun h => e.mp (not_not.mp h)),
      or_iff_not_imp_left.mpr (fun h => e.mpr (not_not.mp h))⟩

end IU4101ThirdPrefixCircuit
