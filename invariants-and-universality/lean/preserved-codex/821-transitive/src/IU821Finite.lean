import IU821Certificates
import IU821Play

noncomputable section
namespace IU821Internal
open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators

/-! The membership test for the tree is a finite counting test. Neither
existence of an infinite continuation nor an internal oracle for measure
is needed by this test. -/
open InvariantsUniversality.Chapter4.Eggleston

def banWidth (B : ClopenCode) : ℕ := B.sup List.length
def banWords (B : ClopenCode) := wordsAt (fun w => w ∈ B) (banWidth B)

def banLegal (B : ClopenCode) (k : ℕ) : Prop :=
  (banWords B).card * 2^k ≤ 2^(banWidth B)

theorem ban_legal_iff (B : ClopenCode) (k : ℕ) :
    banLegal B k ↔ fairHaar B.carrier ≤ (2⁻¹ : ℝ≥0∞)^k := by
  have eq : B.carrier = stageOpen (fun w => w ∈ B) (banWidth B) := by
    ext x
    rw [stage_iff,ClopenCode.carrier_mem]
    constructor
    · rintro ⟨w,hw,c⟩
      exact ⟨w,hw,head_prefix c (Finset.le_sup hw)⟩
    · rintro ⟨w,hw,t⟩
      exact ⟨w,hw,tail_prefix_forces_cylinder t (prefix_self_in_rawCylinder x _)⟩
  rw [eq,stage_mass,ENNReal.div_le_iff (by simp) (by simp),← ENNReal.inv_pow,
    mul_comm ((2:ℝ≥0∞)^k)⁻¹,← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  unfold banLegal banWords
  norm_cast

def scale (b : ℕ → ℕ) : ℕ → ℝ≥0∞ := fun k => (2⁻¹ : ℝ≥0∞)^(b k)

def width (p : ℕ → ℕ) (n : ℕ) :=
  max n ((Finset.range n).sup (fun i => (getTable (p i)).1))

def testPrefix (s : SelectionMeasureI) (b p : ℕ → ℕ) (n : ℕ) (x : Tape) : Prop :=
  ∀ i < n, banLegal (decodedBans p x i) (b i) ∧
    x i = (measureSelectionBits s (decodedBans p x) i).1

theorem finite_approx (s : SelectionMeasureI) (b p : ℕ → ℕ) (n : ℕ) (x : Tape) :
    testPrefix s b p n x ↔ x ∈ approximant s (scale b) p n := by
  simp only [testPrefix,ban_legal_iff,mem_approx,readsAt,scale,mem_ofPred_eq]

theorem finite_local (s : SelectionMeasureI) (b p : ℕ → ℕ) (n : ℕ) (x y : Tape)
    (eq : ∀ i < width p n, x i = y i) :
    testPrefix s b p n x ↔ testPrefix s b p n y := by
  have same (j : ℕ) (l : j < n) : decodedBans p x j = decodedBans p y j := by
    have le : (getTable (p j)).1 ≤ width p n :=
      le_max_of_le_right (Finset.le_sup (f:=fun i => (getTable (p i)).1)
        (Finset.mem_range.mpr l))
    exact congrArg (fun t => readBan ((getTable (p j)).2 t))
      (show (fun i : Fin (getTable (p j)).1 => x i) = (fun i : Fin (getTable (p j)).1 => y i) from
        funext fun i => eq i (i.isLt.trans_le le))
  unfold testPrefix
  refine forall_congr' fun i => imp_congr_ctx Iff.rfl fun l => ?_
  have read : measureSelectionBits s (decodedBans p x) i = measureSelectionBits s (decodedBans p y) i :=
    congrArg (s i) (funext fun j => same _ (j.isLt.trans l))
  rw [same i l,eq i (l.trans_le (le_max_left _ _)),read]

def padWord {m : ℕ} (t : Fin m → Bool) : Tape :=
  fun k => if h : k < m then t ⟨k,h⟩ else false

def accepted (s : SelectionMeasureI) (b p : ℕ → ℕ) (n : ℕ) :
    Finset (Fin (width p n) → Bool) := by
  classical
  exact Finset.univ.filter (fun t => testPrefix s b p n (padWord t))

theorem approx_mass (s : SelectionMeasureI) (b p : ℕ → ℕ) (n : ℕ) :
    fairHaar (approximant s (scale b) p n) =
      (accepted s b p n).card / (2 : ℝ≥0∞)^(width p n) := by
  classical
  have eq : approximant s (scale b) p n =
      ⋃ t ∈ accepted s b p n, rawCylinder (List.ofFn t) := by
    ext x
    rw [← finite_approx]
    constructor
    · intro h
      let t := fun i : Fin (width p n) => x i
      have r : testPrefix s b p n (padWord t) :=
        (finite_local s b p n x _ (by intro i l; simp [padWord,l,t])).mp h
      exact mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,
        prefix_self_in_rawCylinder _ _⟩
    · intro h
      obtain ⟨t,ht,c⟩ := mem_iUnion₂.mp h
      apply (finite_local s b p n (padWord t) x _).mp (Finset.mem_filter.mp ht).2
      change tapePrefix x (List.ofFn t).length = List.ofFn t at c
      rw [List.length_ofFn] at c
      have e : (fun i : Fin (width p n) => x i) = t := List.ofFn_injective c
      intro i l
      simp [padWord,l,← e]
  have dis : (accepted s b p n : Set (Fin (width p n) → Bool)).PairwiseDisjoint
      (fun t => rawCylinder (List.ofFn t)) := by
    intro t _ u _ ne
    apply Set.disjoint_left.mpr
    intro x ht hu
    change tapePrefix x (List.ofFn t).length = List.ofFn t at ht
    change tapePrefix x (List.ofFn u).length = List.ofFn u at hu
    rw [List.length_ofFn] at ht hu
    exact ne (List.ofFn_injective (ht.symm.trans hu))
  rw [eq,measure_biUnion_finset dis (fun _ _ => (rawCylinder_closed _).measurableSet)]
  simp [cylinder_mass,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,ENNReal.inv_pow]

def atLevel (s : SelectionMeasureI) (b : ℕ → ℕ) (k : ℕ) (w : List ℕ) : Prop :=
  let p := fun i : ℕ => w[i]?.getD 0
  2^(width p w.length) ≤ (accepted s b p w.length).card * 2^k


theorem level_iff (s : SelectionMeasureI) (b : ℕ → ℕ) (k : ℕ) (w : List ℕ) :
    atLevel s b k w ↔ listCode w ∈ tableTree s (scale b) ((2⁻¹ : ℝ≥0∞)^k) := by
  let p := fun i : ℕ => w[i]?.getD 0
  have e : w = before p w.length := by
    apply List.ext_getElem
    · simp [before]
    · intro j h _
      simp [before,p]
  have le : atLevel s b k w ↔
      (2⁻¹ : ℝ≥0∞)^k ≤ fairHaar (approximant s (scale b) p w.length) := by
    rw [approx_mass,ENNReal.le_div_iff_mul_le (by simp) (by simp),← ENNReal.inv_pow,
      mul_comm ((2:ℝ≥0∞)^k)⁻¹,← div_eq_mul_inv,ENNReal.div_le_iff (by simp) (by simp)]
    norm_cast
  rw [le]
  constructor
  · exact fun h => ZFSet.mem_range.mpr ⟨⟨w,p,e,h⟩,rfl⟩
  · intro h
    obtain ⟨⟨v,q,eq,m⟩,r⟩ := ZFSet.mem_range.mp h
    change listCode v = listCode w at r
    obtain rfl := list_injective r
    have a : ∀ j < v.length, p j = q j := by
      intro j hj
      have a := (before_digit (p:=p) (m:=v.length) (n:=j) (k:=p j)).mpr ⟨hj,rfl⟩
      rw [← e,eq] at a
      exact (before_digit.mp a).2.symm
    rwa [approx_prefix s (scale b) a]

end IU821Internal

