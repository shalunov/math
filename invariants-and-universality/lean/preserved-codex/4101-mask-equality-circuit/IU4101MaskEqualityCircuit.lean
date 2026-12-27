import IU4101RawNameCircuit
import IU4101SuccessorCircuit
import IU4101FirstSuccessorAlphabet

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101DenseMixed Classical
noncomputable section
namespace IU4101CircuitExtension
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 16000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def old (u : N M) := cp 0 u

def Edges (E : M.obj) (F : N M → N M → Prop) (g d : N M) :=
  (lo g = 0 ∧ lo d = 0 ∧ IU4102.val E (hi g).v (hi d).v) ∨ (lo g ≠ 0 ∧ F g d)

def Inputs (L : M.obj) (I : N M → N M → Prop) (g j : N M) :=
  (lo g = 0 ∧ IU4102.val L (hi g).v j.v) ∨ (lo g ≠ 0 ∧ I g j)

def Truth (New : M.obj → N M → Prop) (t : M.obj) (g : N M) :=
  if lo g = 0 then M.mem (hi g).v t else New t g

def NumRel (F : N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {a b : Γ → N M}, Num A a → Num A b →
    IU823FO.D A (fun r => F (a r) (b r))

def TruthRel (New : M.obj → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {t : Γ → M.obj} {g : Γ → N M},
    V A t → Num A g → IU823FO.D A (fun r => New (t r) (g r))

private theorem num_val (E : M.obj) {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun r => IU4102.val E (a r).v (b r).v) :=
  ((da.v.ord db.v).mem (V.const E)).congr (fun _ => (val_iff _ _ _).symm)

theorem edges_code (E : M.obj) {F : N M → N M → Prop} (df : NumRel F) : NumRel (Edges E F) := by
  intro Γ A g d dg dd
  exact ((dg.lo.eq (Num.const 0)).and ((dd.lo.eq (Num.const 0)).and (num_val E dg.hi dd.hi))).or
    ((dg.lo.eq (Num.const 0)).neg.and (df dg dd))

theorem inputs_code (L : M.obj) {I : N M → N M → Prop} (di : NumRel I) : NumRel (Inputs L I) := by
  intro Γ A g j dg dj
  exact ((dg.lo.eq (Num.const 0)).and (num_val L dg.hi dj)).or
    ((dg.lo.eq (Num.const 0)).neg.and (di dg dj))

theorem truth_code {New : M.obj → N M → Prop} (dn : TruthRel New) : TruthRel (Truth New) := by
  intro Γ A t g dt dg
  let eq := dg.lo.eq (Num.const 0)
  exact ((eq.imp (dg.hi.v.mem dt)).and (eq.neg.imp (dn dt dg))).congr (fun x => by
    unfold Truth
    by_cases h : lo (g x) = 0 <;> simp [h])

theorem old_read (New : M.obj → N M → Prop) (t : M.obj) (g : N M) :
    Truth New t (old g) ↔ M.mem g.v t := by simp [Truth,old]

theorem active_read (New : M.obj → N M → Prop) (t : M.obj) {g : N M} (g0 : lo g ≠ 0) :
    Truth New t g ↔ New t g := by simp [Truth,g0]

theorem foundation {E E' : M.obj} {F : N M → N M → Prop} (hE : IU4101.Founded M.omega E)
    (down : ∀ g d : N M, F g d → lo d < lo g)
    (ee : ∀ g d : N M, IU4102.val E' g.v d.v ↔ Edges E F g d)
    (me : IU4101.Matrix M.omega E') : IU4101.Founded M.omega E' := by
  intro U subset nonempty
  let V₀ := IU311Internal.cut M M.omega (fun p => M.mem (old (asN M p)).v U)
  have vd (i : N M) : M.mem i.v V₀ ↔ M.mem (old i).v U := by
    unfold V₀ old
    rw [IU311Internal.mem_cut _ (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U)),
      and_iff_right i.ok,asN_v]
  have vsub : M.sub V₀ M.omega := fun p h => ((IU311Internal.mem_cut _
    (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U)) p).mp h).1
  by_cases none : IU4102.void V₀
  · let Occ (l : N M) := ∃ n : N M, lo n = l ∧ M.mem n.v U
    have code : IU823FO.D (base M) (fun x => Occ (asN M x)) := by
      apply IU823FO.D.exN
      let n := Num.norm (V.last (base M))
      exact (n.lo.eq (Num.norm (V.root M)).up).and (n.v.mem (V.const U))
    obtain ⟨x,h⟩ := Classical.not_forall.mp nonempty
    have mem : M.mem x U := Classical.byContradiction h
    let i : N M := ⟨x,subset _ mem⟩
    obtain ⟨l,⟨a,ah,au⟩,minimal⟩ := IU823FO.Machine.least (P:=Occ) code ⟨lo i,i,rfl,mem⟩
    refine ⟨a.v,au,fun j v ju => ?_⟩
    let b : N M := ⟨j,subset _ ju⟩
    rcases (ee a b).mp v with ⟨a0,_,_⟩|⟨_,f⟩
    · have e : old (hi a) = a := by unfold old; rw [←a0,pair_split]
      exact none _ ((vd _).mpr (e.symm ▸ au))
    · exact minimal (lo b) (ah ▸ down a b f) ⟨b,rfl,ju⟩
  · obtain ⟨a,au,min⟩ := hE V₀ vsub none
    let n : N M := ⟨a,vsub _ au⟩
    refine ⟨(old n).v,(vd n).mp au,fun j v ju => ?_⟩
    let b : N M := ⟨j,(IU4101.matrixType me v).2⟩
    rcases (ee (old n) b).mp v with ⟨_,b0,e⟩|⟨nz,_⟩
    · have r : old (hi b) = b := by unfold old; rw [←b0,pair_split]
      rw [old,hi_cp] at e
      exact min _ e ((vd _).mpr (r.symm ▸ ju))
    · exact nz (lo_cp _ _)

def TestHit (L R x : M.obj) (I : N M → N M → Prop) (g : N M) :=
  ∃ j : N M, Inputs L I g j ∧ IU4102.row R j.v x

def EdgeHit (E t : M.obj) (F : N M → N M → Prop) (New : M.obj → N M → Prop) (g : N M) :=
  ∃ d : N M, Edges E F g d ∧ Truth New t d

private theorem old_level {E L R x t : M.obj} {F I : N M → N M → Prop} {New : M.obj → N M → Prop}
    (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (ev : IU4101.Eval M.omega R E L x t) (g : N M) :
    Truth New t (old g) ↔ ¬ TestHit L R x I (old g) ∧ ¬ EdgeHit E t F New (old g) := by
  have inp (j : N M) : Inputs L I (old g) j ↔ IU4102.val L g.v j.v := by simp [Inputs,old]
  have edg (j : N M) : Edges E F (old g) j ↔ lo j = 0 ∧ IU4102.val E g.v (hi j).v := by
    simp [Edges,old]
  have inn : TestHit L R x I (old g) ↔ ∃ j, IU4102.val L g.v j ∧ IU4102.row R j x := by
    constructor
    · rintro ⟨j,l,h⟩
      exact ⟨j.v,(inp j).mp l,h⟩
    · rintro ⟨j,l,h⟩
      let a : N M := ⟨j,(IU4101.matrixType ml l).2⟩
      exact ⟨a,(inp a).mpr l,h⟩
  have enn : EdgeHit E t F New (old g) ↔ ∃ j, IU4102.val E g.v j ∧ M.mem j t := by
    constructor
    · rintro ⟨j,l,h⟩
      obtain ⟨j0,eq⟩ := (edg j).mp l
      have r : old (hi j) = j := by unfold old; rw [←j0,pair_split]
      exact ⟨(hi j).v,eq,(old_read New t _).mp (r.symm ▸ h)⟩
    · rintro ⟨j,l,h⟩
      let a : N M := ⟨j,(IU4101.matrixType me l).2⟩
      exact ⟨old a,(edg _).mpr ⟨lo_cp _ _,(hi_cp _ _).symm ▸ l⟩,(old_read New t _).mpr h⟩
  rw [old_read,inn,enn]
  exact ev.2 _ g.ok

/-- Append actual lower-stratum edges/inputs to a fixed founded Borel
    evaluation circuit. The old evaluator is reused unchanged; local laws
    certify each new stratum and force the standard literal NOR semantics. -/
theorem extend (E L : M.obj) {F I : N M → N M → Prop} {New : M.obj → N M → Prop}
    (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (well : IU4101.Founded M.omega E)
    (fcode : NumRel F) (icode : NumRel I) (ncode : TruthRel New)
    (down : ∀ g d : N M, F g d → lo d < lo g) :
    ∃ E' L', IU4101.Matrix M.omega E' ∧ IU4101.Matrix M.omega L' ∧ IU4101.Founded M.omega E' ∧
      ∀ R x t, IU4101.Eval M.omega R E L x t →
        (∀ g : N M, lo g ≠ 0 →
          (New t g ↔ ¬ TestHit L R x I g ∧ ¬ EdgeHit E t F New g)) →
        ∃ t', IU4101.Eval M.omega R E' L' x t' ∧
          ∀ g : N M, M.mem g.v t' ↔ Truth New t g := by
  obtain ⟨E',e',er⟩ := IU4101Dictionary.actual_matrix (Edges E F) (edges_code E fcode)
  obtain ⟨L',l',lr⟩ := IU4101Dictionary.actual_matrix (Inputs L I) (inputs_code L icode)
  refine ⟨E',L',e',l',foundation well down er e',fun R x t ev h => ?_⟩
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
    · have e : old (hi g) = g := by unfold old; rw [←g0,pair_split]
      exact e ▸ old_level (F:=F) (I:=I) (New:=New) me ml ev (hi g)
    · exact (active_read New t g0).trans (h g g0)
  exact (reads g).trans (out.trans (and_congr (not_congr te) (not_congr ee)))

end IU4101CircuitExtension

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorObservation IU4101BottomRecords IU4101CircuitExtension
open IU4101SuccessorCircuit (found t2 t3 t5 actual_successor_membership_circuit)
open IU4101DenseMixed Classical
noncomputable section
namespace IU4101MaskEqualityCircuit
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def foundIn (t : M.obj) (i j : N M) := M.mem (found i j).v t

def noAt (i j : N M) := cp 1 (cp i j)
def mismatch (i j k : N M) := cp (t2 M) (cp i (cp j k))
def equalAt (i j : N M) := cp (t3 M) (cp i j)

def NewEdges (g d : N M) :=
  let i := lo (hi g)
  let j := hi (hi g)
  (lo g = 1 ∧ d = old (found i j)) ∨
  (lo g = t2 M ∧
    (d = noAt i (hi j) ∨ d = old (found (lo j) (hi j)))) ∨
  (lo g = t3 M ∧ ∃ k : N M, d = mismatch i j k ∨ d = mismatch j i k)

def NoInputs (_ _ : N M) := False

def NewTruth (t : M.obj) (g : N M) :=
  let i := lo (hi g)
  let j := hi (hi g)
  (lo g = 1 → ¬ foundIn t i j) ∧
  (lo g = t2 M → foundIn t i (hi j) ∧ ¬ foundIn t (lo j) (hi j)) ∧
  (lo g = t3 M → ∀ k : N M, foundIn t i k ↔ foundIn t j k)

theorem new_edges_code : NumRel (M:=M) NewEdges := by
  intro Γ A g d dg dd
  let i := dg.hi.lo
  let j := dg.hi.hi
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const 1)).and (dd.eq ((Num.const 0).cp ((Num.const (t5 M)).cp (i.cp j))))
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const (t2 M))).and
      ((dd.eq ((Num.const 1).cp (i.cp j.hi))).or
       (dd.eq ((Num.const 0).cp ((Num.const (t5 M)).cp (j.lo.cp j.hi)))))
  apply IU823FO.D.and (dg.lo.eq (Num.const (t3 M)))
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (dd.up.eq ((Num.const (t2 M)).cp (i.up.cp (j.up.cp k)))).or
    (dd.up.eq ((Num.const (t2 M)).cp (j.up.cp (i.up.cp k))))

theorem no_inputs_code : NumRel (M:=M) NoInputs :=
  fun {_ A _ _} _ _ => IU823FO.D.no A

theorem found_in_code {Γ : Type u} {A : Ctx M Γ} {t : Γ → M.obj} {i j : Γ → N M}
    (dt : V A t) (di : Num A i) (dj : Num A j) : IU823FO.D A (fun x => foundIn (t x) (i x) (j x)) :=
  (((Num.const (t5 M)).cp (di.cp dj)).v.mem dt)

theorem new_truth_code : TruthRel (M:=M) NewTruth := by
  intro Γ A t g dt dg
  let i := dg.hi.lo
  let j := dg.hi.hi
  apply IU823FO.D.and ((dg.lo.eq (Num.const 1)).imp (found_in_code dt i j).neg)
  apply IU823FO.D.and ((dg.lo.eq (Num.const (t2 M))).imp
    ((found_in_code dt i j.hi).and (found_in_code dt j.lo j.hi).neg))
  apply IU823FO.D.imp (dg.lo.eq (Num.const (t3 M)))
  apply IU823FO.D.allN
  let k := Num.norm (V.last A)
  exact (found_in_code dt.up i.up k).iff (found_in_code dt.up j.up k)

theorem new_edges_down (g d : N M) (h : NewEdges g d) : lo d < lo g := by
  have e01 : (0 : N M) < 1 := next _
  have e12 : (1 : N M) < t2 M := next _
  have e23 : t2 M < t3 M := next _
  rcases h with ⟨a,rfl⟩|⟨a,rfl|rfl⟩|⟨a,k,rfl|rfl⟩
  · simpa only [old,lo_cp,a] using e01
  · simpa only [noAt,lo_cp,a] using e12
  · simpa only [old,lo_cp,a] using IU823FO.trans e01 e12
  · simpa only [mismatch,lo_cp,a] using e23
  · simpa only [mismatch,lo_cp,a] using e23

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem neg_found_read (t : M.obj) (i j : N M) :
    Truth NewTruth t (noAt i j) ↔ ¬ foundIn t i j := by
  simp [Truth,NewTruth,noAt,t2,t3]

theorem mismatch_read (t : M.obj) (i j k : N M) :
    Truth NewTruth t (mismatch i j k) ↔ foundIn t i k ∧ ¬ foundIn t j k := by
  simp [Truth,NewTruth,mismatch,t2,t3]

theorem equal_at_read (t : M.obj) (i j : N M) :
    Truth NewTruth t (equalAt i j) ↔ ∀ k : N M, foundIn t i k ↔ foundIn t j k := by
  simp [Truth,NewTruth,equalAt,t2,t3]

theorem new_semantics (E L R x t : M.obj) (g : N M) (g0 : lo g ≠ 0) :
    NewTruth t g ↔
      ¬ TestHit L R x NoInputs g ∧ ¬ EdgeHit E t NewEdges NewTruth g := by
  have empty : ¬ TestHit L R x NoInputs g := by
    rintro ⟨j,h,_⟩
    rcases h with ⟨e,_⟩|⟨_,n⟩
    · exact g0 e
    · exact n
  rw [and_iff_right empty]
  have h (d : N M) : Edges E NewEdges g d ↔ NewEdges g d := by
    unfold Edges
    simp [g0]
  let i := lo (hi g)
  let j := hi (hi g)
  by_cases h1 : lo g = 1
  · have rd : NewTruth t g ↔ ¬ foundIn t i j := by
      simp [NewTruth,i,j,h1,t2,t3]
    have e (d : N M) : NewEdges g d ↔ d = old (found i j) := by
      simp [NewEdges,i,j,h1,t2,t3]
    rw [rd]
    constructor
    · intro a
      rintro ⟨d,ed,hit⟩
      rw [(e d).mp ((h d).mp ed)] at hit
      exact a ((old_read _ _ _).mp hit)
    · intro a b
      exact a ⟨_,(h _).mpr ((e _).mpr rfl),(old_read _ _ _).mpr b⟩
  by_cases h2 : lo g = t2 M
  · have rd : NewTruth t g ↔ foundIn t i (hi j) ∧ ¬ foundIn t (lo j) (hi j) := by
      simp [NewTruth,i,j,h2,t2,t3]
    have e (d : N M) : NewEdges g d ↔ d = noAt i (hi j) ∨ d = old (found (lo j) (hi j)) := by
      simp [NewEdges,i,j,h2,t2,t3]
    rw [rd]
    constructor
    · rintro ⟨a,b⟩ ⟨d,ed,hit⟩
      rcases (e _).mp ((h _).mp ed) with rfl|rfl
      · exact ((neg_found_read _ _ _).mp hit) a
      · exact b ((old_read _ _ _).mp hit)
    · intro a
      exact ⟨Classical.byContradiction (fun b =>
        a ⟨_,(h _).mpr ((e _).mpr (.inl rfl)),(neg_found_read _ _ _).mpr b⟩),
        fun b => a ⟨_,(h _).mpr ((e _).mpr (.inr rfl)),(old_read _ _ _).mpr b⟩⟩
  by_cases h3 : lo g = t3 M
  · have rd : NewTruth t g ↔ ∀ k : N M, foundIn t i k ↔ foundIn t j k := by
      simp [NewTruth,i,j,h3,t2,t3]
    have e (d : N M) : NewEdges g d ↔ ∃ k : N M, d = mismatch i j k ∨ d = mismatch j i k := by
      simp [NewEdges,i,j,h3,t2,t3]
    rw [rd]
    constructor
    · rintro a ⟨d,ed,hit⟩
      obtain ⟨k,rfl|rfl⟩ := (e d).mp ((h d).mp ed)
      · obtain ⟨yes,no⟩ := (mismatch_read _ _ _ _).mp hit
        exact no ((a k).mp yes)
      · obtain ⟨yes,no⟩ := (mismatch_read _ _ _ _).mp hit
        exact no ((a k).mpr yes)
    · intro a k
      constructor
      · intro yes
        exact Classical.byContradiction (fun no => a
          ⟨_,(h _).mpr ((e _).mpr ⟨k,.inl rfl⟩),(mismatch_read _ _ _ _).mpr ⟨yes,no⟩⟩)
      · intro yes
        exact Classical.byContradiction (fun no => a
          ⟨_,(h _).mpr ((e _).mpr ⟨k,.inr rfl⟩),(mismatch_read _ _ _ _).mpr ⟨yes,no⟩⟩)
  · simp [NewTruth,h1,h2,h3]
    rintro ⟨d,ed,_⟩
    have n := (h d).mp ed
    simp [NewEdges,h1,h2,h3] at n

theorem equal_selected_letter_sets (z x A B : M.obj) :
    selectedLetterSet z x A = selectedLetterSet z x B ↔
      ∀ k : N M, Holds z x A (nameAt z x k).v ↔ Holds z x B (nameAt z x k).v := by
  constructor
  · intro e k
    exact (selected_letter_mem _ _ _ _).symm.trans ((iff_of_eq (congrArg (M.mem (nameAt z x k).v) e)).trans
      (selected_letter_mem _ _ _ _))
  · intro h
    apply M.ext
    intro a
    have move {V W : M.obj} (m : ∀ k : N M, Holds z x V (nameAt z x k).v →
        Holds z x W (nameAt z x k).v) : Holds z x V a → Holds z x W a := by
      rintro ⟨j,k,e⟩
      exact e.symm ▸ m (S j) ⟨j,k,rfl⟩
    exact (selected_letter_mem _ _ _ _).trans
      ((Iff.intro (move (fun k => (h k).mp)) (move (fun k => (h k).mpr))).trans
        (selected_letter_mem _ _ _ _).symm)

/-- Uniform genuinely founded Borel decision of equality of the actual
    selected sets at the first-successor alphabet, not raw mask equality. -/
theorem actual_selected_mask_equality_circuit (P : RawPlan M) {C R z s : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (sa : M.mem s P.a) (one : IU4102.succ z s) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧
      IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        ∀ i j : N M, M.mem (equalAt i j).v t ↔
          selectedLetterSet z x (read M (read M x s) i.v) =
            selectedLetterSet z x (read M (read M x s) j.v) := by
  obtain ⟨E,L,me,ml,w,oldEval⟩ := actual_successor_membership_circuit P basis za zv sa one
  obtain ⟨E',L',me',ml',w',extend⟩ := extend E L me ml w new_edges_code no_inputs_code new_truth_code new_edges_down
  refine ⟨E',L',me',ml',w',fun x hx => ?_⟩
  obtain ⟨t,ev,hit⟩ := oldEval x hx
  obtain ⟨t',ev',r⟩ := extend R x t ev (new_semantics E L R x t)
  refine ⟨t',ev',fun i j => (r _).trans ((equal_at_read t i j).trans ?_)⟩
  rw [equal_selected_letter_sets]
  exact forall_congr' fun k => iff_congr (hit i k) (hit j k)

end IU4101MaskEqualityCircuit
