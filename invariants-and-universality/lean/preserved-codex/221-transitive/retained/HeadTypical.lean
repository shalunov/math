import HeadDegrees

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
open MeasureTheory Filter Topology
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {I : Type} {A : SortM Z I}

/-- A countable index set in M, presented by an injection into the actual omega. -/
structure Numbering (A : SortM Z I) where
  num : I → ℕ
  inj : Injective num
  code : Num A.toBox num

def arr (r : Samples A) (i : I) : Tape := (r i).val

/-- These cylinders inspect finitely many bits in finitely many rows. -/
def cylinder (e : Numbering A) (k : ℕ) (s : Samples A) : Set (I → Tape) :=
  {r | ∀ i, e.num i < k → ∀ j : ℕ, j < k → r i j = arr s i j}

theorem open_cylinder (e : Numbering A) (k : ℕ) (s : Samples A) :
    IsOpen (cylinder e k s) := by
  let L := {i : I // e.num i < k}
  let emb : L → Fin k := fun i => ⟨e.num i.val,i.property⟩
  have : Finite L := Finite.of_injective emb (fun _ _ h => Subtype.ext
    (e.inj (congrArg Fin.val h)))
  have h : cylinder e k s = ⋂ i : L, ⋂ j : Fin k,
      {r : I → Tape | r i.val j.val = arr s i.val j.val} := by
    ext r
    simp only [cylinder,Set.mem_ofPred,Set.mem_iInter]
    exact ⟨fun t i j => t _ i.property _ j.isLt,fun t i hi j hj => t ⟨i,hi⟩ ⟨j,hj⟩⟩
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact (isOpen_discrete ({arr s i.val j.val} : Set Bool)).preimage
    ((continuous_apply j.val : Continuous (fun x : Tape => x j.val)).comp
      (continuous_apply i.val : Continuous (fun x : I → Tape => x i.val)))

/-- Membership of an internal point in a varying basic open set. -/
theorem codedCylinder {T : Box Z α} {r s : α → Samples A} {k : α → ℕ}
    (e : Numbering A) (hr : V T (fun t => (maps A (reals Z)).c (r t)))
    (hs : V T (fun t => (maps A (reals Z)).c (s t))) (hk : Num T k) :
    D T (fun t => arr (r t) ∈ cylinder e (k t) (s t)) := by
  let P := T.prod A.toBox
  have i := e.code.comp (f:=Prod.snd) (V.snd T A.toBox)
  have x := evalM (A:=A) (B:=reals Z) (f:=fun p : α × I => r p.1)
    (x:=Prod.snd) (hr.up A.toBox) (V.snd T A.toBox)
  have y := evalM (A:=A) (B:=reals Z) (f:=fun p : α × I => s p.1)
    (x:=Prod.snd) (hs.up A.toBox) (V.snd T A.toBox)
  have j := Num.last P
  have v := ((j.v.mem (x.up (N Z))).iff (j.v.mem (y.up (N Z))))
  have eq : D (P.prod (N Z)) (fun t =>
      arr (r t.1.1) t.1.2 t.2 = arr (s t.1.1) t.1.2 t.2) := by
    apply v.congr
    intro t
    change (nat t.2 ∈ IU1082.real (arr (r t.1.1) t.1.2) ↔
      nat t.2 ∈ IU1082.real (arr (s t.1.1) t.1.2)) ↔ _
    rw [IU1082.mem_real,IU1082.mem_real]
    cases arr (r t.1.1) t.1.2 t.2 <;> cases arr (s t.1.1) t.1.2 t.2 <;> decide
  exact D.each A.toBox ((i.lt (hk.up A.toBox)).imp
    (D.each (N Z) ((j.lt ((hk.up A.toBox).up (N Z))).imp eq)))

/-- An M-set of triples (level, length, centre). Only these triples are read. -/
abbrev Cover (M : U) := {w : U // w ∈ M}

def opens (e : Numbering A) (w : Cover M) (n : ℕ) : Set (I → Tape) :=
  {x | ∃ k : ℕ, ∃ s : Samples A,
    pair (nat n) (pair (nat k) ((maps A (reals Z)).c s)) ∈ w.val ∧ x ∈ cylinder e k s}

theorem open_level (e : Numbering A) (w : Cover M) (n : ℕ) :
    IsOpen (opens e w n) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨k,s,h,hx⟩
  exact ⟨cylinder e k s,fun _ hy => ⟨k,s,h,hy⟩,open_cylinder e k s,hx⟩

theorem codedLevel (e : Numbering A) (w : Cover M) :
    D ((maps A (reals Z)).toBox.prod (N Z))
      (fun t => arr t.1 ∈ opens e w t.2) := by
  let S := (maps A (reals Z)).toBox
  let P := S.prod (N Z)
  let Q := P.prod (N Z)
  have x := ((V.fst S (N Z)).up (N Z)).up S
  have n := ((V.snd S (N Z)).up (N Z)).up S
  have k := (Num.last P).up S
  have y := V.snd Q S
  have h := (n.pairing (k.v.pairing y)).mem (V.const w.property)
  exact D.some (N Z) (D.some S (h.and (codedCylinder e
    (r:=fun t : (((Samples A × ℕ) × ℕ) × Samples A) => t.1.1.1)
    (s:=Prod.snd) x y k)))

inductive Mode where
  | fair
  | category

/-- The open levels cover the exceptions in measure and give the good
dense open sets in category. We evaluate codes on the full product,
then restrict the tests to the arrays whose graphs belong to M. -/
def Valid (e : Numbering A) (m : Mode) (w : Cover M) : Prop :=
  match m with
  | .fair => ∀ n : ℕ, Measure.infinitePi (fun _ : I => fairHaar) (opens e w n) ≤
      (2 : ℝ≥0∞)⁻¹ ^ n
  | .category => ∀ n : ℕ, Dense (opens e w n)

def Good (e : Numbering A) (m : Mode) (w : Cover M) (x : I → Tape) : Prop :=
  match m with
  | .fair => ∃ n : ℕ, x ∉ opens e w n
  | .category => ∀ n : ℕ, x ∈ opens e w n

def Typically (e : Numbering A) (m : Mode) (p : Samples A → Prop) :=
  ∃ w : Cover M, Valid e m w ∧ ∀ r, Good e m w (arr r) → p r

theorem codedGood (e : Numbering A) (m : Mode) (w : Cover M) :
    D (maps A (reals Z)).toBox (fun r => Good e m w (arr r)) := by
  cases m
  · exact D.some (N Z) (codedLevel e w).not
  · exact D.each (N Z) (codedLevel e w)

theorem fair_semantics (e : Numbering A) (w : Cover M) (h : Valid e .fair w) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : I => fairHaar), Good e .fair w x := by
  let μ := Measure.infinitePi (fun _ : I => fairHaar)
  apply ae_iff.mpr
  apply le_antisymm _ bot_le
  have bound (n : ℕ) : μ {x | ¬ Good e .fair w x} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    apply le_trans _ (h n)
    exact measure_mono fun x hx => by_contra fun hn => hx ⟨n,hn⟩
  exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)) bound

theorem category_semantics (e : Numbering A) (w : Cover M) (h : Valid e .category w) :
    ∀ᶠ x in residual (I → Tape), Good e .category w x :=
  eventually_countable_forall.mpr fun n => residual_of_dense_open (open_level e w n) (h n)

theorem always (a : Samples A) (e : Numbering A) (m : Mode) {p : Samples A → Prop} (h : ∀ r, p r) :
    Typically e m p := by
  cases m
  · refine ⟨⟨∅,Z.empty⟩,?_,fun r _ => h r⟩
    intro n
    simp [opens]
  · let S := (maps A (reals Z)).toBox
    let B := (N Z).prod ((N Z).prod S)
    refine ⟨⟨B.set,B.ok⟩,?_,fun r _ => h r⟩
    intro n
    have eq : opens e ⟨B.set,B.ok⟩ n = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact ⟨0,a,(B.spec _).mpr ⟨(n,0,a),rfl⟩,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    rw [eq]
    exact dense_univ

end InternalRHead
