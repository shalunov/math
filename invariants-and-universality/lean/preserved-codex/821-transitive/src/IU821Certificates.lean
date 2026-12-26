import IU821TableTree

noncomputable section
namespace IU821Internal
open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators

open InvariantsUniversality.Chapter4.Eggleston

abbrev Basis := Word → Prop
def basicOpen (B : Basis) : Set Tape := {x | ∃ w, B w ∧ x ∈ rawCylinder w}

theorem basis_open (B : Basis) : IsOpen (basicOpen B) := by
  rw [show basicOpen B = ⋃ w : {w // B w}, rawCylinder w.val from by
    ext x
    simp [basicOpen]]
  exact isOpen_iUnion (fun w => rawCylinder_open w.val)

theorem head_prefix {x : Tape} {w : Word} (h : x ∈ rawCylinder w)
    {n : ℕ} (le : w.length ≤ n) : w.IsPrefix (tapePrefix x n) := by
  exact (show tapePrefix x w.length = w from h) ▸ tapePrefix_isPrefix x le

def DenseCode (B : Basis) : Prop :=
  ∀ w : Word, ∃ t p : Word, w.IsPrefix t ∧ p.IsPrefix t ∧ B p

theorem denseCode_iff (B : Basis) : DenseCode B ↔ Dense (basicOpen B) := by
  constructor
  · intro d
    apply dense_iff_inter_open.mpr
    rintro V o ⟨x,hx⟩
    obtain ⟨n,_,sub⟩ := InvariantsUniversality.JPCube.exists_prefix o hx 0
    obtain ⟨t,p,ht,hp,b⟩ := d (tapePrefix x n)
    obtain ⟨y,hy⟩ := rawCylinders_nonempty t
    rw [← rawCylinder_at] at sub
    exact ⟨y,sub (tail_prefix_forces_cylinder ht hy),p,b,tail_prefix_forces_cylinder hp hy⟩
  · intro d w
    obtain ⟨x,hw,p,b,hp⟩ := d.inter_open_nonempty _ (rawCylinder_open w)
      (rawCylinders_nonempty w)
    exact ⟨tapePrefix x (max w.length p.length),p,head_prefix hw (le_max_left _ _),
      head_prefix hp (le_max_right _ _),b⟩

theorem cylinder_mass_same {w v : Word} (e : w.length = v.length) :
    fairHaar (rawCylinder w) = fairHaar (rawCylinder v) := by
  obtain ⟨x,hx⟩ := rawCylinders_nonempty w
  obtain ⟨y,hy⟩ := rawCylinders_nonempty v
  have a : rawCylinder w = PiNat.cylinder x w.length :=
    (congrArg rawCylinder (show tapePrefix x w.length = w from hx)).symm.trans (rawCylinder_at _ _)
  have b : rawCylinder v = PiNat.cylinder y v.length :=
    (congrArg rawCylinder (show tapePrefix y v.length = v from hy)).symm.trans (rawCylinder_at _ _)
  rw [a,b,e,haar_cylinder_eq _ x y]

theorem cylinder_mass (w : Word) :
    fairHaar (rawCylinder w) = (2⁻¹ : ℝ≥0∞)^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have split := congrArg fairHaar (rawCylinder_split w)
    rw [measure_union (rawCylinder_disjoint w) (rawCylinder_closed _).measurableSet,
      cylinder_mass_same (v:=w++[b]) (w:=w++[false]) (by simp),
      cylinder_mass_same (v:=w++[b]) (w:=w++[true]) (by simp),
      ← two_mul,ih] at split
    rw [List.length_append,List.length_singleton,pow_succ,← div_eq_mul_inv,
      ENNReal.eq_div_iff (by simp) (by simp)]
    exact split.symm

def wordsAt (B : Basis) (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun t => ∃ w, B w ∧ w.IsPrefix (List.ofFn t)

def stageOpen (B : Basis) (n : ℕ) : Set Tape :=
  ⋃ t ∈ wordsAt B n, rawCylinder (List.ofFn t)

theorem stage_iff (B : Basis) (n : ℕ) (x : Tape) :
    x ∈ stageOpen B n ↔ ∃ w, B w ∧ w.IsPrefix (tapePrefix x n) := by
  classical
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := mem_iUnion₂.mp h
    obtain ⟨w,b,p⟩ := (Finset.mem_filter.mp ht).2
    change tapePrefix x (List.ofFn t).length = List.ofFn t at e
    rw [List.length_ofFn] at e
    exact ⟨w,b,e.symm ▸ p⟩
  · intro h
    exact mem_iUnion₂.mpr ⟨fun i => x i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
      prefix_self_in_rawCylinder x n⟩

theorem stage_mass (B : Basis) (n : ℕ) :
    fairHaar (stageOpen B n) = (wordsAt B n).card / (2:ℝ≥0∞)^n := by
  have dis : (wordsAt B n : Set (Fin n → Bool)).PairwiseDisjoint
      (fun t => rawCylinder (List.ofFn t)) := by
    intro t _ u _ ne
    apply Set.disjoint_left.mpr
    intro x ht hu
    change tapePrefix x (List.ofFn t).length = List.ofFn t at ht
    change tapePrefix x (List.ofFn u).length = List.ofFn u at hu
    rw [List.length_ofFn] at ht hu
    exact ne (List.ofFn_injective (ht.symm.trans hu))
  unfold stageOpen
  rw [measure_biUnion_finset dis (fun _ _ => (rawCylinder_closed _).measurableSet)]
  simp [cylinder_mass,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,ENNReal.inv_pow]

def BudgetCode (B : Basis) (k : ℕ) : Prop :=
  ∀ n : ℕ, (wordsAt B n).card * 2^k ≤ 2^n

theorem budgetCode_iff (B : Basis) (k : ℕ) :
    BudgetCode B k ↔ fairHaar (basicOpen B) ≤ (2⁻¹ : ℝ≥0∞)^k := by
  have e : basicOpen B = ⋃ n, stageOpen B n := by
    ext x
    constructor
    · rintro ⟨w,b,h⟩
      exact mem_iUnion.mpr ⟨w.length,(stage_iff B _ x).mpr
        ⟨w,b,head_prefix h le_rfl⟩⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      obtain ⟨w,b,p⟩ := (stage_iff B _ x).mp hn
      exact ⟨w,b,tail_prefix_forces_cylinder p (prefix_self_in_rawCylinder x n)⟩
  have mono : Monotone (stageOpen B) := by
    intro n m le x h
    obtain ⟨w,b,p⟩ := (stage_iff B _ x).mp h
    exact (stage_iff B _ x).mpr ⟨w,b,p.trans (tapePrefix_isPrefix x le)⟩
  rw [e,mono.measure_iUnion,iSup_le_iff]
  unfold BudgetCode
  apply forall_congr'
  intro n
  rw [stage_mass,ENNReal.div_le_iff (by simp) (by simp),← ENNReal.inv_pow,
    mul_comm ((2:ℝ≥0∞)^k)⁻¹,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_cast

/-- Coding a countable sequence of open sets by actual sets of word indices. -/
def opensCode (B : ℕ → Basis) : Z :=
  ZFSet.range fun i : {p : ℕ × Word // B p.1 p.2} =>
    ZFSet.pair (IU1082.nat i.val.1) (listCode (i.val.2.map Bool.toNat))

def openSequence (M : Z) (U : ℕ → Set Tape) : Prop :=
  ∃ B : ℕ → Basis, opensCode B ∈ M ∧ ∀ n, U n = basicOpen (B n)

def bitIndex (a b c : ℕ) : ℕ := Nat.pair a (Nat.pair b c)

def bitWitness (U : ℕ → Set Tape) (f : Tape → Tape) : Prop :=
  ∀ x n, f x n = true ↔ ∃ j, ∀ k, x ∈ U (bitIndex n j k)

theorem bitWitness.measurable {f : Tape → Tape} {U : ℕ → Set Tape}
    {M : Z} (h : bitWitness U f) (u : openSequence M U) : Measurable f := by
  obtain ⟨B,_,e⟩ := u
  refine measurable_pi_iff.mpr fun n => measurable_to_bool ?_
  have r : (fun x => f x n) ⁻¹' {true} = ⋃ j, ⋂ k, U (bitIndex n j k) := by
    ext x
    simp [h x n]
  rw [r]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k =>
    (e _).symm ▸ (basis_open (B (bitIndex n j k))).measurableSet

def selectorGraph (M : Z) (f : Tape → Tape) : Z :=
  ZFSet.range fun x : {x // realIn M x} => ZFSet.pair (IU1082.real x.val) (IU1082.real (f x.val))

def codedSelector (M : Z) (f : Tape → Tape) : Prop :=
  Measurable f ∧ (∀ x, realIn M x → realIn M (f x)) ∧ selectorGraph M f ∈ M ∧
    ∃ U : ℕ → Set Tape, openSequence M U ∧ bitWitness U f

def LocalSelection (M R : Z) : Prop :=
  (∃ f : Tape → Tape, codedSelector M f ∧
    ∃ E : ℕ → Set Tape, openSequence M E ∧
      (∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) ∧
      ∀ x, realIn M x → x ∉ ⋂ n, E n → holds R x (f x)) ∧
  (∃ g : Tape → Tape, codedSelector M g ∧
    ∃ D : ℕ → Set Tape, openSequence M D ∧
      (∀ n, Dense (D n)) ∧
      ∀ x, realIn M x → x ∈ ⋂ n, D n → holds R x (g x))

end IU821Internal
