import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IsLUB
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace InvariantsUniversality.JPCube

abbrev Cantor := ℕ → Bool

local instance boolXor : AddCommGroup Bool where
  add a b := if a then !b else b
  zero := false
  neg a := a
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  add_comm := by decide
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩
  zsmul := @zsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩ ⟨id⟩
    (@nsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩)

/-- Normalized Haar probability of the compact binary group, with pointwise XOR. -/
noncomputable def fairHaar : Measure Cantor :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Cantor)

instance : IsProbabilityMeasure fairHaar := by
  refine ⟨?_⟩
  simpa [fairHaar] using
    (Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Cantor)))

/-- The normalized group law is invariant under translation by any binary sequence. -/
theorem fairHaar_translate (a : Cantor) :
    fairHaar.map (fun x i => if a i then !x i else x i) = fairHaar := by
  change fairHaar.map (a + ·) = fairHaar
  have : Measure.IsAddLeftInvariant fairHaar := by
    unfold fairHaar
    infer_instance
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self a
end InvariantsUniversality.JPCube
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawRepresentations
noncomputable section
universe u v

/-- The original target, with every subset measurable. A type synonym
keeps this instance separate from the genuine raw Borel space. -/
def QuotientCarrier (Y : Type v) : Type v := Y

instance (Y : Type v) : MeasurableSpace (QuotientCarrier Y) := ⊤

theorem quotient_measurable {Y : Type v} (B : Set (QuotientCarrier Y)) : MeasurableSet B := trivial

variable {Ω : Type u} {Y : Type v} [mΩ : MeasurableSpace Ω]

/-- This is the exact regularity premise needed for the completed push:
only the indicated quotient traces for actual finite raw Borel measures. -/
def RawTraceCompletion (q : Ω→QuotientCarrier Y) : Prop :=
  ∀ ρ : Measure Ω, IsFiniteMeasure ρ → ∀ B : Set (QuotientCarrier Y),
    NullMeasurableSet (q ⁻¹' B) ρ

def rawPush (q : Ω→QuotientCarrier Y) (ρ : Measure Ω) : Measure (QuotientCarrier Y) :=
  @Measure.map (NullMeasurableSpace Ω ρ) _ _ _ q ρ.completion

theorem rawPush_measurable (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] :
    @Measurable (NullMeasurableSpace Ω ρ) _ _ _ q :=
  fun B _=>h ρ inferInstance B

theorem rawPush_apply (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (B : Set (QuotientCarrier Y)) :
    rawPush q ρ B=ρ (q ⁻¹' B) := by
  rw [rawPush,Measure.map_apply (rawPush_measurable q h ρ) (quotient_measurable B)]
  rfl

def RawRepresented (q : Ω→QuotientCarrier Y) (σ : Measure (QuotientCarrier Y)) : Prop :=
  ∃ ρ : Measure Ω, IsFiniteMeasure ρ ∧ rawPush q ρ=σ

end
end InvariantsUniversality.Chapter8.RawRepresentations


open Set Filter Function MeasureTheory
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.RawBudgetGame
noncomputable section

abbrev Tape := JPCube.Cantor
abbrev Word := List Bool

def tapePrefix (x : Tape) (n : ℕ) : Word := List.ofFn (fun i : Fin n=>x i)

@[simp] theorem prefix_length (x : Tape) (n : ℕ) : (tapePrefix x n).length=n :=
  List.length_ofFn

def rawCylinder (p : Word) : Set Tape := {x | tapePrefix x p.length=p}

theorem rawCylinder_eq (p : Word) :
    rawCylinder p=⋂ i : Fin p.length,{x | x i.val=p[i.val]} := by
  ext x
  simp only [rawCylinder,mem_ofPred_eq,mem_iInter]
  constructor
  · intro h i
    have H := congrArg (fun t : Word=>t[i.val]?) h
    have hL : (tapePrefix x p.length)[i.val]? = some (x i) := by
      rw [List.getElem?_eq_getElem (by rw [prefix_length]; exact i.isLt)]
      simp only [tapePrefix,List.getElem_ofFn]
    simpa only [hL,List.getElem?_eq_getElem i.isLt,Option.some.injEq] using H
  · intro h
    apply List.ext_getElem
    · simp only [prefix_length]
    · intro i h' hi
      simpa only [tapePrefix,List.getElem_ofFn] using h ⟨i,hi⟩

theorem rawCylinder_closed (p : Word) : IsClosed (rawCylinder p) := by
  rw [rawCylinder_eq]
  exact isClosed_iInter (fun i=>isClosed_eq (continuous_apply i.val) continuous_const)

end
end InvariantsUniversality.Chapter8.RawBudgetGame
open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

def horizontal {X : Type*} (V : Set (Tape×X)) (t : X) : Set Tape := {r | (r,t)∈V}
def vertical {X : Type*} (V : Set (Tape×X)) (r : Tape) : Set X := {t | (r,t)∈V}

def budget (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^(n+1)

structure RawHitTest where
  levels : ℕ→Set (Tape×Tape)
  open_levels : ∀ n,IsOpen (levels n)
  budget_levels : ∀ n t, fairHaar (horizontal (levels n) t)≤budget n

def RawHitTest.carrier (N : RawHitTest) : Set (Tape×Tape) := ⋂ n,N.levels n

def NoRawHit {Y : Type*} (q : Tape→QuotientCarrier Y) (τ : Measure (QuotientCarrier Y)) : Prop :=
  ∀ N : RawHitTest,∀ᵐ r ∂fairHaar,τ (q '' vertical N.carrier r)=0

theorem rawCylinder_open (p : Word) : IsOpen (rawCylinder p) := by
  rw [rawCylinder_eq]
  refine isOpen_iInter_of_finite (fun i=>?_)
  change IsOpen ((fun x : Tape=>x i.val) ⁻¹' ({p[i.val]} : Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply i.val)

theorem originalFairPrefix844 (n : ℕ) (w : Fin n → Bool) :
    fairHaar {x | ∀ i : Fin n, x i = w i} = ((2 : ℝ≥0∞)^n)⁻¹ := by
  classical
  let E (w : Fin n → Bool) : Set Tape := {x | ∀ i : Fin n, x i = w i}
  have hm (w : Fin n → Bool) : MeasurableSet (E w) := by
    have heq : E w = ⋂ i : Fin n, (fun x : Tape => x i) ⁻¹' {w i} := by ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i : Fin n => (continuous_apply (i : ℕ)).measurable (measurableSet_singleton (w i))
  have htrans (v : Fin n → Bool) : fairHaar (E v) = fairHaar (E w) := by
    let a (i : ℕ) : Bool := if h : i < n then decide (v ⟨i,h⟩ ≠ w ⟨i,h⟩) else false
    let T (x : Tape) (i : ℕ) : Bool := if a i then !x i else x i
    have hT : Continuous T := by
      apply continuous_pi
      intro i
      change Continuous (fun z : Tape => if a i then !z i else z i)
      by_cases h : a i
      · simp only [h,ite_true]
        exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply i)
      · simpa [h] using (continuous_apply i : Continuous (fun z : Tape => z i))
    have ht := InvariantsUniversality.JPCube.fairHaar_translate a
    change fairHaar.map T = fairHaar at ht
    have pre : T ⁻¹' E w = E v := by
      ext x
      change (∀ i : Fin n, T x i = w i) ↔ (∀ i : Fin n, x i = v i)
      have he (i : Fin n) : T x i = w i ↔ x i = v i := by
        dsimp [T,a]
        simp only [dite_eq_left i.isLt]
        cases x i <;> cases v i <;> cases w i <;> decide
      exact forall_congr' he
    have ht' := congrArg (fun p : Measure Tape => p (E w)) ht
    rwa [Measure.map_apply hT.measurable (hm w),pre] at ht'
  have hunion : (⋃ v, E v) = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨fun i => x i,fun _ => rfl⟩⟩
  have hd : Pairwise (Disjoint on E) := by
    intro v v' hn
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hn (funext fun i => (hx i).symm.trans (hx' i))
  have htot : 1 = (2 : ℝ≥0∞)^n * fairHaar (E w) := by
    have h := measure_iUnion (μ := fairHaar) hd hm
    rw [hunion,measure_univ,tsum_fintype] at h
    simp_rw [htrans] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,Fintype.card_fin] at h
    simpa [Nat.cast_pow] using h
  have hpow : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
  have hpfin : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  change fairHaar (E w) = _
  calc
    _ = ((2 : ℝ≥0∞)^n * fairHaar (E w)) * ((2 : ℝ≥0∞)^n)⁻¹ := by
      rw [mul_comm ((2 : ℝ≥0∞)^n), ENNReal.mul_inv_cancel_right hpow hpfin]
    _ = _ := by rw [← htot,one_mul]


def bitCylinder {n : ℕ} (v : Fin n→Bool) : Set Tape := {r | ∀ i : Fin n,r i=v i}

theorem bitCylinder_isClopen {n : ℕ} (v : Fin n→Bool) : IsClopen (bitCylinder v) := by
  let p : Word := List.ofFn v
  have eq : bitCylinder v=rawCylinder p := by
    ext r
    change (∀ i : Fin n,r i=v i) ↔ tapePrefix r p.length = p
    have len : p.length=n := List.length_ofFn
    rw [len]
    constructor
    · intro h
      exact congrArg List.ofFn (funext h)
    · intro h i
      have hx := congrArg (fun l : Word=>l[i.val]?) h
      have e : (tapePrefix r n)[i.val]?=some (r i.val) := by
        rw [List.getElem?_eq_getElem (by rw [prefix_length]; exact i.isLt)]
        simp only [tapePrefix,List.getElem_ofFn]
      rw [e,List.getElem?_eq_getElem (show i.val<p.length from len.symm ▸ i.isLt)] at hx
      simpa only [p,List.getElem_ofFn,Option.some.injEq] using hx
  rw [eq]
  exact ⟨rawCylinder_closed _,rawCylinder_open _⟩
end
end InvariantsUniversality.Chapter8.ClassHitTests
