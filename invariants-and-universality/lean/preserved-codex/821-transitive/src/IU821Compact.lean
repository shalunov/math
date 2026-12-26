import IU821Branch
import IUPrintedLocalSelectionBorelGames821

noncomputable section
namespace IU821Internal
open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators

def firstTape (s : SelectionMeasureI) (b : ℕ → ClopenCode) : Tape :=
  fun n => (measureSelectionBits s b n).1

def secondTape (s : SelectionMeasureI) (b : ℕ → ClopenCode) : Tape :=
  fun n => (measureSelectionBits s b n).2

def padBans (b : ℕ → ClopenCode) (m : ℕ) : ℕ → ClopenCode :=
  fun i => if i < m then b i else ∅

theorem pad_legal {b : ℕ → ClopenCode} {ε : ℕ → ℝ≥0∞} (h : measureLegalBans ε b)
    (m : ℕ) : measureLegalBans ε (padBans b m) := by
  intro n
  unfold padBans
  split
  · exact h n
  · simp [ClopenCode.carrier]

theorem pad_reads (s : SelectionMeasureI) (b : ℕ → ClopenCode) {m i : ℕ} (le : i ≤ m) :
    firstTape s (padBans b m) i = firstTape s b i := by
  have e : (fun j : Fin i => padBans b m j) = (fun j : Fin i => b j) := by
    funext j
    exact ite_eq_left (j.isLt.trans_le le)
  unfold firstTape measureSelectionBits
  rw [e]

/-- A failed ban is witnessed by a legal finite play padded by empty moves. -/
theorem finite_failure (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞)
    (b : ℕ → ClopenCode) (legal : measureLegalBans ε b)
    (n : ℕ) (bad : firstTape s b ∈ (b n).carrier) :
    ∃ c : ℕ → ClopenCode, measureLegalBans ε c ∧
      (∃ m, ∀ i ≥ m, c i = ∅) ∧ firstTape s c ∈ (c n).carrier := by
  obtain ⟨w,hw,inCyl⟩ := ClopenCode.carrier_mem.mp bad
  let m := max (n+1) w.length
  refine ⟨padBans b m,pad_legal legal m,⟨m,fun i hi => ite_eq_right (not_lt.mpr hi)⟩,?_⟩
  have e : padBans b m n = b n := ite_eq_left (lt_of_lt_of_le n.lt_succ_self (le_max_left _ _))
  rw [e]
  refine ClopenCode.carrier_mem.mpr ⟨w,hw,?_⟩
  rw [rawCylinder_eq] at inCyl ⊢
  refine mem_iInter.mpr fun i => ?_
  exact (pad_reads s b (i.isLt.le.trans (le_max_right _ _))).trans (mem_iInter.mp inCyl i)

def FiniteAvoidance (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ c : ℕ → ClopenCode, measureLegalBans ε c →
    (∃ m, ∀ i ≥ m, c i = ∅) → ∀ n, firstTape s c ∉ (c n).carrier

theorem positive_of_finite {s : SelectionMeasureI} {ε : ℕ → ℝ≥0∞}
    (pos : ∀ n, 0 < ε n) (avoid : FiniteAvoidance s ε) :
    fairHaar (measureSelectionProjection s ε) ≠ 0 := by
  intro h
  obtain ⟨b,legal,cover⟩ := fair_null_banned h ε pos
  have hr : firstTape s b ∈ measureSelectionProjection s ε := ⟨b,legal,rfl⟩
  obtain ⟨n,bad⟩ := mem_iUnion.mp (cover hr)
  obtain ⟨c,hc,pad,fail⟩ := finite_failure s ε b legal n bad
  exact avoid c hc pad n fail

/-- An arbitrary measurable sequence reader is locally constant one
coordinate at a time on a positive compact part of any positive Borel set. -/
theorem reader_compact {B : Set Tape} (mB : MeasurableSet B) (mass : fairHaar B ≠ 0)
    {u : Tape → ℕ → ℕ} (mu : Measurable u) :
    ∃ K ⊆ B, IsCompact K ∧ fairHaar K ≠ 0 ∧
      ∀ n x, x ∈ K → ∃ d, ∀ y ∈ K, y ∈ PiNat.cylinder x d → u y n = u x n := by
  obtain ⟨e,ep,small⟩ := ENNReal.exists_pos_sum_of_countable' mass (ℕ × ℕ)
  let D (j : ℕ × ℕ) := {x : Tape | u x j.1 ≠ j.2}
  have mD (j) : MeasurableSet (D j) :=
    ((measurable_pi_iff.mp mu j.1) (measurableSet_singleton j.2)).compl
  choose F sub comp error using fun j =>
    (mD j).exists_isCompact_sdiff_lt (measure_ne_top fairHaar _) (ep j).ne'
  let loss := ⋃ j, D j \ F j
  have ml : MeasurableSet loss :=
    MeasurableSet.iUnion fun j => (mD j).diff (comp j).measurableSet
  have lt : fairHaar loss < fairHaar B :=
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => (error j).le)).trans_lt small
  have h : fairHaar (B \ loss) ≠ 0 := by
    intro zero
    have r : B ⊆ loss ∪ (B \ loss) := by grind
    have := (measure_mono r).trans (measure_union_le (μ:=fairHaar) _ _)
    rw [zero,add_zero] at this
    exact lt.not_ge this
  obtain ⟨K,ks,kc,ke⟩ := (mB.diff ml).exists_isCompact_sdiff_lt
    (measure_ne_top fairHaar _) h
  have km : fairHaar K ≠ 0 := by
    intro zero
    have r : B \ loss ⊆ ((B \ loss) \ K) ∪ K := by grind
    have := (measure_mono r).trans (measure_union_le (μ:=fairHaar) _ _)
    rw [zero,add_zero] at this
    exact ke.not_ge this
  refine ⟨K,ks.trans sdiff_subset,kc,km,fun n x hx => ?_⟩
  let j := (n,u x n)
  have out : x ∈ (F j)ᶜ := fun h => sub j h rfl
  obtain ⟨d,_,rd⟩ := InvariantsUniversality.JPCube.exists_prefix
    (comp j).isClosed.isOpen_compl out 0
  refine ⟨d,fun y hy yc => ?_⟩
  by_contra hn
  exact (ks hy).2 (mem_iUnion.mpr ⟨j,hn,rd yc⟩)

abbrev Lookup := Σ m : ℕ, (Fin m → Bool) → ℕ

def Lookup.read (v : Lookup) (x : Tape) : ℕ := v.2 (fun i => x i)

theorem compact_lookup {K : Set Tape} (kc : IsCompact K) (a : Tape → ℕ)
    (localRead : ∀ x ∈ K, ∃ d, ∀ y ∈ K, y ∈ PiNat.cylinder x d → a y = a x) :
    ∃ v : Lookup, ∀ x ∈ K, Lookup.read v x = a x := by
  classical
  choose d spec using fun x : K => localRead x.val x.property
  obtain ⟨S,cover⟩ := kc.elim_finite_subcover (fun x : K => PiNat.cylinder x.val (d x))
    (fun x => PiNat.isOpen_cylinder _ _ _)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,PiNat.self_mem_cylinder _ _⟩)
  let m := S.sup d
  let P (w : Fin m → Bool) (x : Tape) := x ∈ K ∧ ∀ i : Fin m, x i = w i
  let g (w : Fin m → Bool) := if h : ∃ x, P w x then a h.choose else 0
  refine ⟨⟨m,g⟩,fun x hx => ?_⟩
  let w : Fin m → Bool := fun i => x i
  have hw : ∃ y, P w y := ⟨x,hx,fun _ => rfl⟩
  change g w = a x
  rw [show g w = a hw.choose from dite_eq_left hw]
  obtain ⟨t,st,xt⟩ := mem_iUnion₂.mp (cover hx)
  have yt : hw.choose ∈ PiNat.cylinder t.val (d t) := by
    refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
    exact (hw.choose_spec.2 ⟨i,hi.trans_le (Finset.le_sup st)⟩).trans
      (PiNat.mem_cylinder_iff.mp xt i hi)
  exact (spec t _ hw.choose_spec.1 yt).trans (spec t x hx xt).symm

theorem blank_tail_compact_tables {s : SelectionMeasureI} {ε : ℕ → ℝ≥0∞}
    (pos : ∀ n, 0 < ε n) (avoid : FiniteAvoidance s ε) :
    ∃ (K : Set Tape) (v : ℕ → Lookup), IsCompact K ∧ fairHaar K ≠ 0 ∧
      ∀ x ∈ K, branchReadingProp s ε x (fun n => Lookup.read (v n) x) := by
  obtain ⟨B,u,mB,mu,ae,good⟩ := branchReadingProp_borel_selection s ε
  have m : fairHaar B ≠ 0 := (measure_congr ae).trans_ne (positive_of_finite pos avoid)
  obtain ⟨K,kb,kc,km,loc⟩ := reader_compact mB m mu
  choose v hv using fun n => compact_lookup kc (fun x => u x n) (loc n)
  refine ⟨K,v,kc,km,fun x hx => ?_⟩
  rw [show (fun n => Lookup.read (v n) x) = u x from funext (fun n => hv n x hx)]
  exact good x (kb hx)

end IU821Internal
