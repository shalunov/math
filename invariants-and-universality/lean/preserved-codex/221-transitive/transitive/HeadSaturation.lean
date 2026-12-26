import HeadFairSections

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
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open UltrafilterRepresentation (finite_flip_zero_one)
open Filter Topology

def flips (m : ℕ) : Tape :=
  fun i => if i < m.unpair.1 then m.unpair.2.testBit i else false

theorem flips_finite (m : ℕ) : ∃ k, ∀ i ≥ k, flips m i = false :=
  ⟨m.unpair.1,fun _ h => ite_eq_right (not_lt.mpr h)⟩

theorem flips_complete (g : Tape) (h : ∃ k, ∀ i ≥ k, g i = false) : ∃ m, g = flips m := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨v,hv⟩ := mask g k
  refine ⟨Nat.pair k v,funext fun i => ?_⟩
  by_cases t : i < k
  · simp [flips,t,hv i t]
  · simp [flips,t,hk i (le_of_not_gt t)]

theorem codeFlip {r : α → Tape} (hr : V T (fun a => IU1082.real (r a))) (hm : Num T x) :
    V T (fun a => IU1082.real (rawXor (flips (x a)) (r a))) := by
  apply V.real
  have i := Num.last T
  have z := i.v.mem (hr.up (N Z))
  have b := (i.lt (hm.left.up (N Z))).and (testCode (hm.right.up (N Z)) i)
  apply (b.iff z).not.congr
  intro p
  rw [IU1082.mem_real]
  by_cases lt : p.2 < (x p.1).unpair.1 <;>
    cases a : (x p.1).unpair.2.testBit p.2 <;> cases t : r p.1 p.2 <;>
    simp [flips,rawXor,lt,t,a]

def shifted (Z : TransitiveZF M) (m : ℕ) (r : R M) : R M :=
  ⟨rawXor (flips m) r.val,
    (codeFlip (T:=N Z) (V.const r.property) (Num.const m)).memM 0⟩

def missed (B : Basis) (m : ℕ) :=
  {r : Tape | ∀ i < m, rawXor (flips i) r ∈ basicOpen B}

theorem missed_open (B : Basis) (m : ℕ) : IsOpen (missed B m) := by
  have eq : missed B m = ⋂ i : Fin m, rawXor (flips i.val) ⁻¹' basicOpen B := by
    ext x
    simp only [mem_iInter,mem_preimage,missed,mem_ofPred_eq]
    exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun _ =>
    (IU821Internal.basis_open B).preimage (rawXor_translate_cont _)

theorem missed_invariant (B : Basis) (g : Tape) (hg : ∃ k, ∀ i ≥ k, g i = false) :
    rawXor g ⁻¹' (⋂ m, missed B m) = ⋂ m, missed B m := by
  have step (r : Tape) (h : r ∈ ⋂ m, missed B m) : rawXor g r ∈ ⋂ m, missed B m := by
    refine mem_iInter.mpr fun m i _ => ?_
    obtain ⟨t,ht⟩ := flips_finite i
    obtain ⟨k,hk⟩ := hg
    have f : ∃ n, ∀ j ≥ n, rawXor (flips i) g j = false :=
      ⟨max t k,fun j hj => by
        simp [rawXor,ht j ((le_max_left _ _).trans hj),hk j ((le_max_right _ _).trans hj)]⟩
    obtain ⟨l,hl⟩ := flips_complete _ f
    have eq : rawXor (flips i) (rawXor g r) = rawXor (flips l) r := by
      rw [← hl]
      funext j
      unfold rawXor
      cases flips i j <;> cases g j <;> cases r j <;> rfl
    rw [eq]
    exact mem_iInter.mp h (l+1) l (Nat.lt_succ_self _)
  ext r
  exact ⟨fun h => by simpa only [rawXor_add_cancel] using step (rawXor g r) h,step r⟩

theorem small_missed (B : Basis) (h : fairHaar (basicOpen B)ᶜ ≠ 0) (n : ℕ) :
    ∃ m, fairHaar (missed B m) ≤ (2⁻¹ : ℝ≥0∞)^n := by
  have v (m) := (missed_open B m).measurableSet
  have choice := finite_flip_zero_one _ (MeasurableSet.iInter v).nullMeasurableSet
    (missed_invariant B)
  have zero : fairHaar (⋂ m, missed B m) = 0 := by
    apply choice.resolve_right
    intro one
    apply h
    have sub : (⋂ m, missed B m) ⊆ basicOpen B := by
      intro x hx
      obtain ⟨i,hi⟩ := flips_complete (fun _ => false) ⟨0,fun _ _ => rfl⟩
      have t := mem_iInter.mp hx (i+1) i (Nat.lt_succ_self _)
      rw [← hi] at t
      exact t
    have e : fairHaar (basicOpen B) = 1 := le_antisymm prob_le_one
      (one.ge.trans (measure_mono sub))
    rw [prob_compl_eq_one_sub (IU821Internal.basis_open B).measurableSet,e,tsub_self]
  have anti : Antitone (missed B) := fun _ _ le _ hx i hi => hx _ (hi.trans_le le)
  have t := tendsto_measure_iInter_atTop (fun i => (v i).nullMeasurableSet (μ:=fairHaar))
    anti ⟨0,measure_ne_top _ _⟩
  rw [zero] at t
  have p : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)^n :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))
  obtain ⟨m,hm⟩ := (t.eventually (gt_mem_nhds p)).exists
  exact ⟨m,hm.le⟩

end InternalRHead
