import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IsLUB
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Part
import Mathlib.Data.Nat.PSub
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Constructions
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Haar.Basic

section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace InvariantsUniversality.JPCube

abbrev Cantor := ℕ → Bool

theorem exists_prefix {U : Set Cantor} (ho : IsOpen U) {x : Cantor} (hx : x ∈ U)
    (k : ℕ) : ∃ n, k ≤ n ∧ PiNat.cylinder x n ⊆ U := by
  obtain ⟨_, ⟨y,n,rfl⟩, hy, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx ho
  refine ⟨max k n, le_max_left _ _, ?_⟩
  intro z hz
  apply hsub
  refine PiNat.mem_cylinder_iff.mpr ?_
  intro i hi
  exact (PiNat.mem_cylinder_iff.mp hz i (lt_of_lt_of_le hi (le_max_right k n))).trans
    (PiNat.mem_cylinder_iff.mp hy i hi)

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
end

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

@[simp] theorem prefix_zero (x : Tape) : tapePrefix x 0=[] := rfl

theorem prefix_succ (x : Tape) (n : ℕ) : tapePrefix x (n+1)=tapePrefix x n++[x n] := by
  unfold tapePrefix
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

def rawCylinder (p : Word) : Set Tape := {x | tapePrefix x p.length=p}

@[simp] theorem rawCylinder_empty : rawCylinder []=univ := by
  ext x
  simp [rawCylinder]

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

theorem rawCylinder_branch (p : Word) (b : Bool) :
    rawCylinder (p++[b]) = rawCylinder p ∩ {x | x p.length=b} := by
  ext x
  change (tapePrefix x (p++[b]).length=p++[b]) ↔ tapePrefix x p.length=p ∧ x p.length=b
  rw [List.length_append,List.length_singleton,prefix_succ]
  constructor
  · intro h
    have H := congrArg (List.take p.length) h
    have ht : p.length≤(tapePrefix x p.length).length := (prefix_length x p.length).ge
    rw [List.take_append_of_le_length ht,List.take_append_of_le_length (le_refl _)] at H
    have he : tapePrefix x p.length=p := by
      simpa only [List.take_of_length_le (prefix_length x p.length).le,List.take_length] using H
    rw [he] at h
    exact ⟨he, List.singleton_inj.mp (List.append_cancel_left h)⟩
  · rintro ⟨hp,hb⟩
    rw [hp,hb]

theorem rawCylinder_split (p : Word) :
    rawCylinder p=rawCylinder (p++[false]) ∪ rawCylinder (p++[true]) := by
  ext x
  rw [rawCylinder_branch,rawCylinder_branch]
  cases h : x p.length <;> simp [h]

theorem rawCylinder_disjoint (p : Word) :
    Disjoint (rawCylinder (p++[false])) (rawCylinder (p++[true])) := by
  rw [rawCylinder_branch,rawCylinder_branch]
  exact Set.disjoint_left.mpr fun _ hx h=> Bool.false_ne_true (hx.2.symm.trans h.2)

def liveLevel (live : Word→Prop) [DecidablePred live] (n : ℕ) (p : Word) : Set Tape :=
  match n with
  | 0 => if live p then rawCylinder p else ∅
  | n+1 => liveLevel live n (p++[false]) ∪ liveLevel live n (p++[true])

theorem liveLevel_closed (live : Word→Prop) [DecidablePred live] (n : ℕ) (p : Word) :
    IsClosed (liveLevel live n p) := by
  induction n generalizing p with
  | zero =>
    rw [liveLevel]
    split
    · exact rawCylinder_closed p
    · exact isClosed_empty
  | succ n ih => exact (ih _).union (ih _)

theorem liveLevel_subset_cylinder (live : Word→Prop) [DecidablePred live] (n : ℕ) (p : Word) :
    liveLevel live n p⊆rawCylinder p := by
  induction n generalizing p with
  | zero =>
    rw [liveLevel]
    split
    · exact Subset.rfl
    · exact empty_subset _
  | succ n ih =>
    simpa only [liveLevel,rawCylinder_split p] using union_subset_union (ih (p++[false])) (ih (p++[true]))

theorem mem_liveLevel_prefix (live : Word→Prop) [DecidablePred live] (n : ℕ) (p : Word)
    (x : Tape) :
    x∈liveLevel live n p ↔ x∈rawCylinder p ∧ live (tapePrefix x (p.length+n)) := by
  induction n generalizing p with
  | zero =>
    rw [liveLevel,Nat.add_zero]
    by_cases hp : x∈rawCylinder p
    · change tapePrefix x p.length=p at hp
      simp only [hp]
      split <;> simp_all [rawCylinder]
    · split <;> simp_all
  | succ n ih =>
    rw [liveLevel,mem_union,ih,ih]
    simp only [List.length_append,List.length_singleton]
    have he : p.length+1+n=p.length+(n+1) := by omega
    rw [he,← or_and_right,← mem_union,← rawCylinder_split]

theorem liveLevel_antitone (live : Word→Prop) [DecidablePred live]
    (parent : ∀ p b,live (p++[b])→live p) :
    Antitone (fun n=>liveLevel live n []) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  have h := (mem_liveLevel_prefix live (n+1) [] x).mp hx
  apply (mem_liveLevel_prefix live n [] x).mpr
  refine ⟨h.1,parent _ (x n) ?_⟩
  simpa only [List.length_nil,zero_add,prefix_succ] using h.2

def liveBody (live : Word→Prop) [DecidablePred live] : Set Tape :=
  ⋂ n,liveLevel live n []

theorem liveBody_compact (live : Word→Prop) [DecidablePred live] : IsCompact (liveBody live) :=
  (isClosed_iInter (fun n=>liveLevel_closed live n [])).isCompact

theorem liveBody_iff (live : Word→Prop) [DecidablePred live] (x : Tape) :
    x∈liveBody live ↔ ∀ n,live (tapePrefix x n) := by
  simp only [liveBody,mem_iInter,mem_liveLevel_prefix,rawCylinder_empty,mem_univ,List.length_nil,
    zero_add,true_and]

def levelTotal (g : Word→ℝ) (n : ℕ) (p : Word) : ℝ :=
  match n with
  | 0 => g p
  | n+1 => levelTotal g n (p++[false])+levelTotal g n (p++[true])

theorem levelTotal_mono {g h : Word→ℝ} (hh : ∀ p,g p≤h p) (n : ℕ) (p : Word) :
    levelTotal g n p≤levelTotal h n p := by
  induction n generalizing p with
  | zero => exact hh p
  | succ n ih => exact add_le_add (ih _) (ih _)

def cylMass (ρ : Measure Tape) (p : Word) : ℝ := ρ.real (rawCylinder p)

theorem cylMass_sum (ρ : Measure Tape) [IsFiniteMeasure ρ] (p : Word) :
    cylMass ρ (p++[false])+cylMass ρ (p++[true])=cylMass ρ p := by
  unfold cylMass
  rw [← measureReal_union (rawCylinder_disjoint p) (rawCylinder_closed _).measurableSet,
    ← rawCylinder_split]

theorem levelTotal_mass (ρ : Measure Tape) [IsFiniteMeasure ρ] (n : ℕ) (p : Word) :
    levelTotal (cylMass ρ) n p=cylMass ρ p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [levelTotal,ih,cylMass_sum]

theorem levelTotal_indicator (ρ : Measure Tape) [IsFiniteMeasure ρ]
    (live : Word→Prop) [DecidablePred live] (n : ℕ) (p : Word) :
    ρ.real (liveLevel live n p)=levelTotal (fun z=>if live z then cylMass ρ z else 0) n p := by
  induction n generalizing p with
  | zero =>
    rw [liveLevel,levelTotal]
    split
    · rfl
    · exact measureReal_empty
  | succ n ih =>
    rw [liveLevel,levelTotal,measureReal_union _ (liveLevel_closed _ _ _).measurableSet,ih,ih]
    exact (rawCylinder_disjoint p).mono (liveLevel_subset_cylinder live n _)
      (liveLevel_subset_cylinder live n _)

theorem levelTotal_local_lower (ρ : Measure Tape) [IsFiniteMeasure ρ] (g : Word→ℝ)
    (err : ℕ→ℝ)
    (step : ∀ p,g p-cylMass ρ p*err p.length ≤ g (p++[false])+g (p++[true])) :
    ∀ n p,g p-cylMass ρ p*(∑ i ∈ Finset.range n,err (p.length+i))≤levelTotal g n p := by
  intro n
  induction n with
  | zero =>
    intro p
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero,sub_zero,levelTotal,le_rfl]
  | succ n ih =>
    intro p
    have hs := step p
    have a := ih (p++[false])
    have b := ih (p++[true])
    have es : (∑ i ∈ Finset.range (n+1),err (p.length+i)) =
        err p.length + ∑ i ∈ Finset.range n,err ((p.length+1)+i) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    simp only [List.length_append,List.length_singleton] at a b
    rw [es,mul_add,← cylMass_sum ρ p] at ⊢
    rw [← cylMass_sum ρ p] at hs
    simp only [add_mul] at hs
    simp only [add_mul,levelTotal]
    linarith only [hs,a,b]

/-- A mass-budget certificate on actual dyadic cylinders yields a genuine
compact set of the specified mass, for an arbitrary finite raw law. -/
theorem actual_cylinder_budget_compact (ρ : Measure Tape) [IsProbabilityMeasure ρ]
    (live : Word→Prop) [DecidablePred live] (g : Word→ℝ) (err : ℕ→ℝ) (ε : ℝ)
    (parent : ∀ p b,live (p++[b])→live p)
    (hcap : ∀ p,g p≤cylMass ρ p) (hoff : ∀ p,¬live p→g p≤0)
    (he : ∀ n,(∑ i ∈ Finset.range n,err i)≤ε)
    (step : ∀ p,g p-cylMass ρ p*err p.length ≤ g (p++[false])+g (p++[true])) :
    IsCompact (liveBody live) ∧ g []-ε≤ρ.real (liveBody live) := by
  refine ⟨liveBody_compact live,?_⟩
  have lower (n : ℕ) : g []-ε≤ρ.real (liveLevel live n []) := by
    have a := levelTotal_local_lower ρ g err step n []
    have hu : cylMass ρ []=1 := by rw [cylMass,rawCylinder_empty,probReal_univ]
    simp only [hu,List.length_nil,zero_add,one_mul] at a
    refine (sub_le_sub_left (he n) _).trans (a.trans ?_)
    rw [levelTotal_indicator ρ live n []]
    exact levelTotal_mono (fun p=>by split <;> rename_i H; exact hcap p; exact hoff p H) n []
  have hlim : Tendsto (fun n=>ρ (liveLevel live n [])) atTop (𝓝 (ρ (liveBody live))) :=
    tendsto_measure_iInter_atTop (fun n=>(liveLevel_closed live n []).measurableSet.nullMeasurableSet)
      (liveLevel_antitone live parent) ⟨0,measure_ne_top _ _⟩
  have hrlim : Tendsto (fun n=>ρ.real (liveLevel live n [])) atTop (𝓝 (ρ.real (liveBody live))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
  exact ge_of_tendsto hrlim (Filter.Eventually.of_forall lower)

#print axioms actual_cylinder_budget_compact
end
end InvariantsUniversality.Chapter8.RawBudgetGame


open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawBudgetGame
noncomputable section

abbrev Claim := Bool→ℚ

structure Round where
  ask : Claim
  answer : Bool

abbrev History := List Round

def bitsOf (H : History) : Word := H.map Round.answer

def historyBudget (v : ℚ) (H : History) : ℚ :=
  H.getLast?.elim v (fun r=>r.ask r.answer)

@[simp] theorem historyBudget_empty (v : ℚ) : historyBudget v []=v := rfl

@[simp] theorem historyBudget_append (v : ℚ) (H : History) (c : Claim) (b : Bool) :
    historyBudget v (H++[⟨c,b⟩])=c b := by
  unfold historyBudget
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

@[simp] theorem bitsOf_append (H : History) (c : Claim) (b : Bool) :
    bitsOf (H++[⟨c,b⟩])=bitsOf H++[b] := List.map_append ..

/-- Claim each absolute child budget within its actual cylinder mass.
Positive children must leave slack for rational continuation. Both
players' moves are countable; passing from total natural-number play to
these legal histories only rejects the first invalid move. -/
def LegalClaim (ρ : Measure Tape) (v : ℚ) (H : History) (c : Claim) : Prop :=
  (∀ b,0≤c b ∧ (c b=0 ∨ (c b:ℝ)<cylMass ρ (bitsOf H++[b]))) ∧
    historyBudget v H≤c false+c true

inductive LegalFollowing (ρ : Measure Tape) (v : ℚ) (agrees : History→Round→Prop) :
    History→Prop
  | nil : LegalFollowing ρ v agrees []
  | append {H : History} {c : Claim} {b : Bool} :
      LegalFollowing ρ v agrees H → LegalClaim ρ v H c → 0<c b → agrees H ⟨c,b⟩ →
        LegalFollowing ρ v agrees (H++[⟨c,b⟩])

theorem lawful_budget_guard (ρ : Measure Tape) (v : ℚ)
    (hv : 0<v) (hV : (v:ℝ)<cylMass ρ []) (agrees : History→Round→Prop)
    {H : History} (ok : LegalFollowing ρ v agrees H) :
    0<historyBudget v H ∧ (historyBudget v H:ℝ)<cylMass ρ (bitsOf H) := by
  cases ok with
  | nil => exact ⟨hv,hV⟩
  | @append H c b _ legal pos _ =>
    rw [historyBudget_append,bitsOf_append]
    exact ⟨pos,(legal.1 b).2.resolve_left pos.ne'⟩

def AgreesI (s : History→Claim) (H : History) (r : Round) : Prop := r.ask=s H

def AgreesII (s : History→Claim→Bool) (H : History) (r : Round) : Prop :=
  r.answer=s H r.ask

/-- A legal infinite play, represented by its actual coherent finite
transcripts. Each successor gives the actual next rational claim and bit. -/
def LegalPlay (ρ : Measure Tape) (v : ℚ) (agrees : History→Round→Prop)
    (x : Tape) (H : ℕ→History) : Prop :=
  H 0=[] ∧ ∀ n, LegalFollowing ρ v agrees (H n) ∧
    ∃ c : Claim,H (n+1)=H n++[⟨c,x n⟩]

def IWinning (ρ : Measure Tape) (v : ℚ) (A : Set Tape) (s : History→Claim) : Prop :=
  (∀ H,LegalFollowing ρ v (AgreesI s) H → LegalClaim ρ v H (s H)) ∧
    ∀ x H, LegalPlay ρ v (AgreesI s) x H → x∈A

def IIWinning (ρ : Measure Tape) (v : ℚ) (A : Set Tape) (s : History→Claim→Bool) : Prop :=
  (∀ H,LegalFollowing ρ v (AgreesII s) H → ∀ c, LegalClaim ρ v H c → 0<c (s H c)) ∧
    ∀ x H, LegalPlay ρ v (AgreesII s) x H → x∉A

/-- This is only determinacy of the displayed countable-move game for
this actual set and rational initial budget, not global AD in Lean. -/
def BudgetGameDetermined (ρ : Measure Tape) (v : ℚ) (A : Set Tape) : Prop :=
  (∃ s,IWinning ρ v A s) ∨ (∃ s,IIWinning ρ v A s)

abbrev Offer := History→Bool→Option Claim

def pathReadReverse (offer : Offer) : Word→Option History
  | [] => some []
  | b::p => (pathReadReverse offer p).bind (fun H=>
      (offer H b).map (fun c=>H++[⟨c,b⟩]))

def pathRead (offer : Offer) (p : Word) : Option History := pathReadReverse offer p.reverse

@[simp] theorem pathRead_nil (offer : Offer) : pathRead offer []=some [] := rfl

theorem pathRead_append (offer : Offer) (p : Word) (b : Bool) :
    pathRead offer (p++[b])=(pathRead offer p).bind (fun H=>
      (offer H b).map (fun c=>H++[⟨c,b⟩])) := by
  simp only [pathRead,List.reverse_append,List.reverse_singleton,List.singleton_append,pathReadReverse]

theorem pathRead_append_iff (offer : Offer) (p : Word) (b : Bool) (J : History) :
    pathRead offer (p++[b])=some J ↔
      ∃ H c,pathRead offer p=some H ∧ offer H b=some c ∧ J=H++[⟨c,b⟩] := by
  rw [pathRead_append]
  cases eq : pathRead offer p with
  | none => simp
  | some H =>
    cases ec : offer H b with
    | none => simp [ec]
    | some c => simp [ec,eq_comm]

def readLive (offer : Offer) (p : Word) : Prop := ∃ H,pathRead offer p=some H

instance (offer : Offer) : DecidablePred (readLive offer) :=
  fun p=>if h : (pathRead offer p).isSome then
    isTrue (by cases e : pathRead offer p <;> simp_all [readLive])
  else isFalse (by cases e : pathRead offer p <;> simp_all [readLive])

theorem readLive_parent (offer : Offer) (p : Word) (b : Bool) :
    readLive offer (p++[b]) → readLive offer p := by
  rintro ⟨J,hJ⟩
  obtain ⟨H,c,hH,_,_⟩ := (pathRead_append_iff offer p b J).mp hJ
  exact ⟨H,hH⟩

theorem readHistory_lawful (ρ : Measure Tape) (v : ℚ) (agrees : History→Round→Prop)
    (offer : Offer)
    (valid : ∀ H c b,LegalFollowing ρ v agrees H → offer H b=some c →
      LegalClaim ρ v H c ∧ 0<c b ∧ agrees H ⟨c,b⟩) :
    ∀ p H,pathRead offer p=some H → bitsOf H=p ∧ LegalFollowing ρ v agrees H := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro H hp
    have H0 : H=[] := (Option.some.inj hp).symm
    subst H
    exact ⟨rfl,.nil⟩
  | append_singleton p b ih =>
    intro J hJ
    obtain ⟨H,c,hH,ho,rfl⟩ := (pathRead_append_iff offer p b J).mp hJ
    obtain ⟨hp,hh⟩ := ih H hH
    obtain ⟨legal,pos,isTrue⟩ := valid H c b hh ho
    exact ⟨by rw [bitsOf_append,hp],.append hh legal pos isTrue⟩

theorem readLive_play (ρ : Measure Tape) (v : ℚ) (agrees : History→Round→Prop)
    (offer : Offer)
    (valid : ∀ H c b,LegalFollowing ρ v agrees H → offer H b=some c →
      LegalClaim ρ v H c ∧ 0<c b ∧ agrees H ⟨c,b⟩)
    {x : Tape} (hx : x∈liveBody (readLive offer)) :
    ∃ H : ℕ→History, LegalPlay ρ v agrees x H := by
  have hall := (liveBody_iff (readLive offer) x).mp hx
  choose H e using hall
  refine ⟨H,?_,?_⟩
  · exact (Option.some.inj (e 0)).symm
  · intro n
    refine ⟨(readHistory_lawful ρ v agrees offer valid _ _ (e n)).2,?_⟩
    have en := e (n+1)
    rw [prefix_succ] at en
    obtain ⟨J,c,hJ,_,h⟩ := (pathRead_append_iff offer _ _ _).mp en
    have ee : J=H n := Option.some.inj (hJ.symm.trans (e n))
    exact ⟨c,ee ▸ h⟩

#print axioms readLive_play
end
end InvariantsUniversality.Chapter8.RawBudgetGame


open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawBudgetGame
noncomputable section

def iOffer (s : History→Claim) : Offer :=
  fun H b=>if 0<s H b then some (s H) else none

theorem iOffer_valid (ρ : Measure Tape) (v : ℚ) (A : Set Tape)
    (s : History→Claim) (wins : IWinning ρ v A s) :
    ∀ H c b,LegalFollowing ρ v (AgreesI s) H → iOffer s H b=some c →
      LegalClaim ρ v H c ∧ 0<c b ∧ AgreesI s H ⟨c,b⟩ := by
  intro H c b hH h
  unfold iOffer at h
  split at h
  · rename_i pos
    have e := Option.some.inj h
    subst c
    exact ⟨wins.1 H hH,pos,rfl⟩
  · cases h

def iNodeMass (s : History→Claim) (v : ℚ) (p : Word) : ℝ :=
  (pathRead (iOffer s) p).elim 0 (fun H=>(historyBudget v H:ℝ))

theorem iNodeMass_child (s : History→Claim) (v : ℚ) (p : Word) (H : History)
    (h : pathRead (iOffer s) p=some H) (c0 : ∀ b,0≤s H b) (b : Bool) :
    iNodeMass s v (p++[b])=s H b := by
  rw [iNodeMass,pathRead_append,h]
  simp only [Option.bind_some,iOffer]
  by_cases pos : 0<s H b
  · simp only [ite_eq_left pos,Option.map_some,Option.elim_some,historyBudget_append]
  · have zero : s H b=0 := (le_of_not_gt pos).antisymm (c0 b)
    rw [ite_eq_right pos,Option.map_none,Option.elim_none,zero,Rat.cast_zero]

/-- Winning the actual lower-budget game produces a compact subset
of the original payoff, of at least the initial budget. -/
theorem rawBudget_I_win_compact (ρ : Measure Tape) [IsProbabilityMeasure ρ] (v : ℚ)
    (hv : 0<v) (hV : (v:ℝ)<1) (A : Set Tape)
    (s : History→Claim) (wins : IWinning ρ v A s) :
    ∃ K : Set Tape,IsCompact K ∧ K⊆A ∧ (v:ℝ)≤ρ.real K := by
  have valid := iOffer_valid ρ v A s wins
  have atNode := readHistory_lawful ρ v (AgreesI s) (iOffer s) valid
  have cap (p : Word) : iNodeMass s v p≤cylMass ρ p := by
    cases e : pathRead (iOffer s) p with
    | none =>
      rw [iNodeMass,e,Option.elim_none]
      exact measureReal_nonneg
    | some H =>
      obtain ⟨hp,hh⟩ := atNode p H e
      have hg := lawful_budget_guard ρ v hv
        (show (v:ℝ)<cylMass ρ [] by rwa [cylMass,rawCylinder_empty,probReal_univ]) (AgreesI s) hh
      rw [iNodeMass,e,Option.elim_some,← hp]
      exact hg.2.le
  have off (p : Word) : ¬readLive (iOffer s) p → iNodeMass s v p≤0 := by
    cases e : pathRead (iOffer s) p with
    | none => simp only [iNodeMass,e,Option.elim_none,le_rfl,implies_true]
    | some H => intro hp; exact (hp ⟨H,e⟩).elim
  have step (p : Word) : iNodeMass s v p - cylMass ρ p*0 ≤
      iNodeMass s v (p++[false])+iNodeMass s v (p++[true]) := by
    cases e : pathRead (iOffer s) p with
    | none => simp only [iNodeMass,pathRead_append,e,Option.bind_none,Option.elim_none,
        mul_zero,sub_zero,add_zero,le_rfl]
    | some H =>
      have hp := (atNode p H e).2
      have hc := wins.1 H hp
      rw [iNodeMass_child s v p H e (fun b=>(hc.1 b).1),
        iNodeMass_child s v p H e (fun b=>(hc.1 b).1),iNodeMass,e,Option.elim_some,mul_zero,sub_zero]
      exact_mod_cast hc.2
  obtain ⟨hK,mK⟩ := actual_cylinder_budget_compact ρ (readLive (iOffer s))
    (iNodeMass s v) (fun _=>0) 0 (readLive_parent _) cap off (fun _=>by simp) step
  refine ⟨_,hK,?_,?_⟩
  · intro x hx
    obtain ⟨H,hH⟩ := readLive_play ρ v (AgreesI s) (iOffer s) valid hx
    exact wins.2 x H hH
  · simpa only [iNodeMass,pathRead_nil,Option.elim_some,historyBudget_empty,sub_zero] using mK

#print axioms rawBudget_I_win_compact
end
end InvariantsUniversality.Chapter8.RawBudgetGame


open Set Filter Function MeasureTheory
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.RawBudgetGame
noncomputable section

def iiValues (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool)
    (H : History) (b : Bool) : Set ℝ :=
  {r | ∃ c : Claim,LegalClaim ρ v H c ∧ s H c=b ∧ (c b:ℝ)=r}

def iiFloor (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool)
    (H : History) (b : Bool) : ℝ := by
  classical
  exact if (iiValues ρ v s H b).Nonempty then sInf (iiValues ρ v s H b)
    else cylMass ρ (bitsOf H++[b])

theorem iiValues_lowerBound (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool)
    (H : History) (b : Bool) : BddBelow (iiValues ρ v s H b) :=
  ⟨0,by rintro _ ⟨c,h,_,rfl⟩; exact_mod_cast (h.1 b).1⟩

theorem iiFloor_bounds (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool)
    (H : History) (b : Bool) : 0 ≤ iiFloor ρ v s H b ∧
      iiFloor ρ v s H b≤cylMass ρ (bitsOf H++[b]) := by
  classical
  unfold iiFloor
  split
  · rename_i h
    refine ⟨le_csInf h (by rintro _ ⟨c,legal,_,rfl⟩; exact_mod_cast (legal.1 b).1),?_⟩
    obtain ⟨_,c,legal,ans,rfl⟩ := h
    calc
      sInf (iiValues ρ v s H b)≤(c b:ℝ) :=
        csInf_le (iiValues_lowerBound ρ v s H b) ⟨c,legal,ans,rfl⟩
      _ ≤ cylMass ρ (bitsOf H++[b]) := by
        rcases (legal.1 b).2 with e|lt
        · rw [e,Rat.cast_zero]
          exact measureReal_nonneg
        · exact lt.le
  · exact ⟨measureReal_nonneg,le_rfl⟩

theorem iiFloor_le_legal_reply (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool)
    (H : History) (c : Claim) (legal : LegalClaim ρ v H c) (b : Bool) (ans : s H c=b) :
    iiFloor ρ v s H b≤c b := by
  classical
  have hm : (c b:ℝ)∈iiValues ρ v s H b := ⟨c,legal,ans,rfl⟩
  rw [iiFloor,ite_eq_left (show (iiValues ρ v s H b).Nonempty from ⟨_,hm⟩)]
  exact csInf_le (iiValues_lowerBound ρ v s H b) hm

theorem iiFloor_sum_bound (ρ : Measure Tape) (v : ℚ) (A : Set Tape)
    (s : History→Claim→Bool) (wins : IIWinning ρ v A s)
    (H : History) (hH : LegalFollowing ρ v (AgreesII s) H) :
    iiFloor ρ v s H false+iiFloor ρ v s H true≤historyBudget v H := by
  by_contra! contra
  let d := (iiFloor ρ v s H false+iiFloor ρ v s H true-(historyBudget v H:ℝ))/4
  have hd : 0<d := by dsimp [d]; linarith only [contra]
  have near (b : Bool) : ∃ r : ℚ,0≤r ∧ (r=0 ∨ (r:ℝ)<cylMass ρ (bitsOf H++[b])) ∧
      iiFloor ρ v s H b-d<(r:ℝ) ∧ (0<r → (r:ℝ) < iiFloor ρ v s H b) := by
    have hu := iiFloor_bounds ρ v s H b
    rcases eq_or_lt_of_le hu.1 with h0|hpos
    · refine ⟨0,le_rfl,Or.inl rfl,?_,fun hh=>False.elim (lt_irrefl _ hh)⟩
      rw [Rat.cast_zero,← h0]
      linarith only [hd]
    · have ht : max 0 (iiFloor ρ v s H b-d) < iiFloor ρ v s H b :=
        max_lt hpos (sub_lt_self _ hd)
      obtain ⟨r,hl,hr⟩ := exists_rat_btwn ht
      have hpos' : (0:ℝ)<(r:ℝ) := (le_max_left _ _).trans_lt hl
      have hposQ : 0<r := by exact_mod_cast hpos'
      exact ⟨r,hposQ.le,Or.inr (hr.trans_le hu.2),(le_max_right _ _).trans_lt hl,fun _=>hr⟩
  choose r hr hrc hnear hstrict using near
  have legal : LegalClaim ρ v H r := by
    refine ⟨fun b=>⟨hr b,hrc b⟩,?_⟩
    have h := hnear false
    have k := hnear true
    exact_mod_cast (show (historyBudget v H:ℝ)≤(r false:ℝ)+(r true:ℝ) by
      dsimp [d] at h k; linarith only [contra,h,k])
  let b := s H r
  have hb : 0<r b := wins.1 H hH r legal
  exact (hstrict b hb).not_ge (iiFloor_le_legal_reply ρ v s H r legal b rfl)

def iiGoodClaim (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ)
    (H : History) (b : Bool) (c : Claim) : Prop :=
  LegalClaim ρ v H c ∧ s H c=b ∧
  (c b:ℝ) ≤ iiFloor ρ v s H b+err (bitsOf H).length*cylMass ρ (bitsOf H++[b]) ∧
    iiFloor ρ v s H b<cylMass ρ (bitsOf H++[b])

theorem iiGoodClaim_exists (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ)
    (he : ∀ n,0<err n) (H : History) (b : Bool)
    (h : iiFloor ρ v s H b<cylMass ρ (bitsOf H++[b])) :
    ∃ c,iiGoodClaim ρ v s err H b c := by
  classical
  have ne : (iiValues ρ v s H b).Nonempty := by
    by_contra hn
    rw [iiFloor,ite_eq_right hn] at h
    exact lt_irrefl _ h
  have hp : 0<cylMass ρ (bitsOf H++[b]) :=
    (iiFloor_bounds ρ v s H b).1.trans_lt h
  have epos : 0<err (bitsOf H).length*cylMass ρ (bitsOf H++[b]) := mul_pos (he _) hp
  have hi : sInf (iiValues ρ v s H b)<
      iiFloor ρ v s H b+err (bitsOf H).length*cylMass ρ (bitsOf H++[b]) := by
    conv_rhs => rw [iiFloor,ite_eq_left ne]
    exact lt_add_of_pos_right _ epos
  obtain ⟨_,⟨c,hc,hs,rfl⟩,hv⟩ := exists_lt_of_csInf_lt ne hi
  exact ⟨c,hc,hs,hv.le,h⟩

def iiOffer (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ) : Offer := by
  classical
  exact fun H b=> if p : ∃ c,iiGoodClaim ρ v s err H b c then some p.choose else none

theorem iiOffer_spec (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ)
    (H : History) (b : Bool) (c : Claim) (h : iiOffer ρ v s err H b=some c) :
    iiGoodClaim ρ v s err H b c := by
  classical
  unfold iiOffer at h
  split at h
  · rename_i p
    have e := Option.some.inj h
    exact e ▸ p.choose_spec
  · cases h

theorem iiOffer_valid (ρ : Measure Tape) (v : ℚ) (A : Set Tape)
    (s : History→Claim→Bool) (err : ℕ→ℝ) (wins : IIWinning ρ v A s) :
    ∀ H c b,LegalFollowing ρ v (AgreesII s) H → iiOffer ρ v s err H b=some c →
      LegalClaim ρ v H c ∧ 0<c b ∧ AgreesII s H ⟨c,b⟩ := by
  intro H c b hH h
  obtain ⟨hc,hs,_,_⟩ := iiOffer_spec ρ v s err H b c h
  refine ⟨hc,?_,hs.symm⟩
  have pos := wins.1 H hH c hc
  rwa [hs] at pos

def iiBudget (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ)
    (p : Word) : ℝ :=
  (pathRead (iiOffer ρ v s err) p).elim (cylMass ρ p) (fun H=>(historyBudget v H:ℝ))

def iiNodeMass (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ)
    (p : Word) : ℝ := cylMass ρ p-iiBudget ρ v s err p

theorem iiBudget_child (ρ : Measure Tape) (v : ℚ) (s : History→Claim→Bool) (err : ℕ→ℝ)
    (he : ∀ n,0<err n) (p : Word) (H : History)
    (h : pathRead (iiOffer ρ v s err) p=some H) (hp : bitsOf H=p) (b : Bool) :
    iiBudget ρ v s err (p++[b]) ≤
      iiFloor ρ v s H b+err p.length*cylMass ρ (p++[b]) := by
  classical
  rw [iiBudget,pathRead_append,h,Option.bind_some]
  cases e : iiOffer ρ v s err H b with
  | none =>
    have hh : ¬iiFloor ρ v s H b<cylMass ρ (bitsOf H++[b]) := by
      intro hlt
      have ne := iiGoodClaim_exists ρ v s err he H b hlt
      rw [iiOffer,dite_eq_left ne] at e
      cases e
    have hl : cylMass ρ (p++[b]) ≤ iiFloor ρ v s H b := by simpa only [hp] using le_of_not_gt hh
    simp only [Option.map_none,Option.elim_none]
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg (he _).le measureReal_nonneg))
  | some c =>
    simpa only [Option.map_some,Option.elim_some,historyBudget_append,hp] using
      (iiOffer_spec ρ v s err H b c e).2.2.1

theorem rawBudget_II_win_compact
    (ρ : Measure Tape) [IsProbabilityMeasure ρ] (v : ℚ)
    (hv : 0<v) (hV : (v:ℝ)<1) (A : Set Tape)
    (s : History→Claim→Bool) (wins : IIWinning ρ v A s)
    (ε : ℝ) (hε : 0<ε) :
    ∃ K : Set Tape,IsCompact K ∧ K⊆Aᶜ ∧ 1-(v:ℝ)-ε≤ρ.real K := by
  let err (n : ℕ) := ε*((1/2 : ℝ)^n-(1/2 : ℝ)^(n+1))
  have herr (n : ℕ) : 0<err n := by
    dsimp [err]
    apply mul_pos hε
    rw [pow_succ]
    have hp : 0<(1/2 : ℝ)^n := pow_pos (by norm_num) _
    linarith only [hp]
  have esum (n : ℕ) : (∑ i ∈ Finset.range n,err i)≤ε := by
    have he (i : ℕ) : err i=ε*(1/2 : ℝ)^i-ε*(1/2 : ℝ)^(i+1) := mul_sub _ _ _
    have eq (n : ℕ) : (∑ i ∈ Finset.range n,err i)=ε-ε*(1/2 : ℝ)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih,he]
        ring
    rw [eq]
    exact sub_le_self _ (mul_nonneg hε.le (pow_nonneg (by norm_num) _))
  let offer := iiOffer ρ v s err
  have valid := iiOffer_valid ρ v A s err wins
  have atNode := readHistory_lawful ρ v (AgreesII s) offer valid
  have cap (p : Word) : iiNodeMass ρ v s err p≤cylMass ρ p := by
    cases e : pathRead offer p with
    | none =>
      unfold iiNodeMass iiBudget
      rw [show pathRead (iiOffer ρ v s err) p=none from e,Option.elim_none,sub_self]
      exact measureReal_nonneg
    | some H =>
      obtain ⟨_,hh⟩ := atNode p H e
      have hg := lawful_budget_guard ρ v hv
        (show (v:ℝ)<cylMass ρ [] by rwa [cylMass,rawCylinder_empty,probReal_univ]) (AgreesII s) hh
      unfold iiNodeMass iiBudget
      rw [show pathRead (iiOffer ρ v s err) p=some H from e,Option.elim_some]
      exact sub_le_self _ (by exact_mod_cast hg.1.le)
  have off (p : Word) : ¬readLive offer p → iiNodeMass ρ v s err p≤0 := by
    cases e : pathRead offer p with
    | none =>
      simp only [iiNodeMass,iiBudget,show pathRead (iiOffer ρ v s err) p=none from e,
        Option.elim_none,sub_self,le_rfl,implies_true]
    | some H => intro hp; exact (hp ⟨H,e⟩).elim
  have step (p : Word) : iiNodeMass ρ v s err p-cylMass ρ p*err p.length≤
      iiNodeMass ρ v s err (p++[false])+iiNodeMass ρ v s err (p++[true]) := by
    cases e : pathRead offer p with
    | none =>
      have e' (b : Bool) : pathRead offer (p++[b])=none := by rw [pathRead_append,e]; rfl
      have ef : ∀ z, pathRead offer z=none → iiNodeMass ρ v s err z=0 := fun z hz=>by
        simp only [iiNodeMass,iiBudget,show pathRead (iiOffer ρ v s err) z=none from hz,
          Option.elim_none,sub_self]
      rw [ef p e,ef _ (e' false),ef _ (e' true),add_zero]
      exact sub_le_self _ (mul_nonneg measureReal_nonneg (herr _).le)
    | some H =>
      obtain ⟨hp,hh⟩ := atNode p H e
      have hsum := iiFloor_sum_bound ρ v A s wins H hh
      have e0 := iiBudget_child ρ v s err herr p H e hp false
      have e1 := iiBudget_child ρ v s err herr p H e hp true
      unfold iiNodeMass
      rw [show iiBudget ρ v s err p = (historyBudget v H:ℝ) by
        simp only [iiBudget,show pathRead (iiOffer ρ v s err) p=some H from e,Option.elim_some]]
      rw [← cylMass_sum ρ p,add_mul]
      linarith only [hsum,e0,e1,mul_comm (err p.length) (cylMass ρ (p++[false])),
        mul_comm (err p.length) (cylMass ρ (p++[true]))]
  obtain ⟨hK,mK⟩ := actual_cylinder_budget_compact ρ (readLive offer)
    (iiNodeMass ρ v s err) err ε (readLive_parent _) cap off esum step
  refine ⟨_,hK,?_,?_⟩
  · intro x hx
    obtain ⟨H,hH⟩ := readLive_play ρ v (AgreesII s) offer valid hx
    exact wins.2 x H hH
  · simpa only [iiNodeMass,iiBudget,pathRead_nil,Option.elim_some,historyBudget_empty,
      cylMass,rawCylinder_empty,probReal_univ] using mK

#print axioms rawBudget_II_win_compact
end
end InvariantsUniversality.Chapter8.RawBudgetGame


open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawBudgetGame
noncomputable section

theorem completion_of_sum_of_outer_mass (ρ : Measure Tape) [IsProbabilityMeasure ρ]
    (A : Set Tape) (hsum : ρ.real A+ρ.real Aᶜ=1) : NullMeasurableSet A ρ := by
  let B := toMeasurable ρ A
  have mB : MeasurableSet B := measurableSet_toMeasurable ρ A
  have AB : A⊆B := subset_toMeasurable ρ A
  have mAB : ρ.real B=ρ.real A := congrArg ENNReal.toReal (measure_toMeasurable A)
  have h1 : ρ.real B+ρ.real Bᶜ=1 :=
    (measureReal_add_measureReal_compl mB).trans probReal_univ
  have h2 : ρ.real (Aᶜ∩B)+ρ.real (Aᶜ\B)=ρ.real Aᶜ :=
    measureReal_inter_add_sdiff mB
  have e : Aᶜ\B=Bᶜ := by
    ext x
    exact ⟨fun hx=>hx.2,fun hx=>⟨fun ha=>hx (AB ha),hx⟩⟩
  rw [e] at h2
  have hz : ρ (Aᶜ∩B)=0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (by linarith only [h1,h2,mAB,hsum])
  have e' : B\A=Aᶜ∩B := by ext x; exact and_comm
  have E : B=ᵐ[ρ] A := by
    apply ae_eq_set.mpr
    constructor
    · rwa [e']
    · rw [sdiff_eq_empty.mpr AB,measure_empty]
  exact mB.nullMeasurableSet.congr E

/-- Only these concrete budget games for the single actual set are used.
The probability space is the original raw Cantor law, not assumed Haar. -/
theorem rawBudgetDeterminacy_completion (ρ : Measure Tape) [IsProbabilityMeasure ρ]
    (A : Set Tape)
    (det : ∀ v : ℚ,0<v→(v:ℝ)<1→BudgetGameDetermined ρ v A) :
    NullMeasurableSet A ρ := by
  have hu : ρ.real A≤1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hv : ρ.real Aᶜ≤1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have lo : 1≤ρ.real A+ρ.real Aᶜ := by
    simpa only [union_compl_self,probReal_univ] using (measureReal_union_le (μ:=ρ) A Aᶜ)
  apply completion_of_sum_of_outer_mass ρ A
  refine le_antisymm ?_ lo
  by_contra! bad
  have gap : 1-ρ.real Aᶜ<ρ.real A := by linarith only [bad]
  obtain ⟨v,lv,uv⟩ := exists_rat_btwn gap
  have hvp : (0:ℝ)<(v:ℝ) := (sub_nonneg.mpr hv).trans_lt lv
  have hV : (v:ℝ)<1 := uv.trans_le hu
  have vr : 0<v := by exact_mod_cast hvp
  rcases det v vr hV with ⟨i,win⟩|⟨j,win⟩
  · obtain ⟨K,hK,KA,mK⟩ := rawBudget_I_win_compact ρ v vr hV A i win
    have ac : Aᶜ⊆Kᶜ := compl_subset_compl.mpr KA
    have k := measureReal_mono (μ:=ρ) ac
    rw [measureReal_compl hK.measurableSet,probReal_univ] at k
    linarith only [lv,mK,k]
  · let ε := (ρ.real A-(v:ℝ))/2
    have hε : 0<ε := by dsimp [ε]; linarith only [uv]
    obtain ⟨K,hK,KA,mK⟩ := rawBudget_II_win_compact ρ v vr hV A j win ε hε
    have ac : A⊆Kᶜ := by simpa only [compl_compl] using compl_subset_compl.mpr KA
    have k := measureReal_mono (μ:=ρ) ac
    rw [measureReal_compl hK.measurableSet,probReal_univ] at k
    dsimp [ε] at mK
    linarith only [uv,mK,k]

universe u
open InvariantsUniversality.Chapter8.RawRepresentations

/-- Only the relevant rational-budget games on the actual trace sets.
This is the local determinacy instance used, without any ambient global AD. -/
def RawTraceBudgetDetermined {Y : Type u} (q : Tape→QuotientCarrier Y) : Prop :=
  ∀ ρ : Measure Tape, IsProbabilityMeasure ρ → ∀ B : Set (QuotientCarrier Y),
    ∀ v : ℚ,0<v→(v:ℝ)<1→BudgetGameDetermined ρ v (q ⁻¹' B)

theorem rawTraceCompletion_from_concrete_budget_determinacy {Y : Type u}
    (q : Tape→QuotientCarrier Y) (h : RawTraceBudgetDetermined q) : RawTraceCompletion q := by
  intro ρ fin B
  let := fin
  by_cases hm : ρ univ=0
  · have hz : ρ=0 := Measure.measure_univ_eq_zero.mp hm
    exact NullMeasurableSet.of_null (by rw [hz]; rfl)
  let η : Measure Tape := (ρ univ)⁻¹ • ρ
  let : IsProbabilityMeasure η := ⟨by
    change (ρ univ)⁻¹*ρ univ=1
    exact ENNReal.inv_mul_cancel hm (measure_ne_top _ _)⟩
  have ha : ρ≪η := by
    intro s hs
    change (ρ univ)⁻¹*ρ s=0 at hs
    exact (mul_eq_zero.mp hs).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  exact (rawBudgetDeterminacy_completion η (q ⁻¹' B) (h η inferInstance B)).mono_ac ha

#print axioms rawBudgetDeterminacy_completion
#print axioms rawTraceCompletion_from_concrete_budget_determinacy
end
end InvariantsUniversality.Chapter8.RawBudgetGame

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section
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

def readBlock (start bits : ℕ) (r : Tape) : Fin bits→Bool := fun i=>r (start+i.val)

theorem rawCylinder_open (p : Word) : IsOpen (rawCylinder p) := by
  rw [rawCylinder_eq]
  refine isOpen_iInter_of_finite (fun i=>?_)
  change IsOpen ((fun x : Tape=>x i.val) ⁻¹' ({p[i.val]} : Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply i.val)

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

/-- The literal group addition on the fair binary tape. -/
def rawXor (a b : Tape) : Tape := fun i=>if a i then !(b i) else b i

theorem rawXor_comm (a b : Tape) : rawXor a b=rawXor b a := by
  funext i
  unfold rawXor
  cases a i <;> cases b i <;> rfl

theorem rawXor_add_cancel (a b : Tape) : rawXor a (rawXor a b)=b := by
  funext i
  unfold rawXor
  cases a i <;> cases b i <;> rfl

theorem rawXor_translate_to (a b : Tape) : rawXor (rawXor a b) a=b := by
  rw [rawXor_comm (rawXor a b) a,rawXor_add_cancel]

theorem rawXor_cont : Continuous (fun z : Tape×Tape=>rawXor z.1 z.2) := by
  refine continuous_pi (fun i=>?_ )
  let f (w : Bool×Bool) : Bool := if w.1 then !w.2 else w.2
  have c₁ := (continuous_apply i : Continuous (fun x : Tape=>x i)).comp
    (continuous_fst : Continuous (fun x : Tape×Tape=>x.1))
  have c₂ := (continuous_apply i : Continuous (fun x : Tape=>x i)).comp
    (continuous_snd : Continuous (fun x : Tape×Tape=>x.2))
  exact (continuous_of_discreteTopology (f:=f)).comp (c₁.prodMk c₂)

theorem rawXor_translate_cont (a : Tape) : Continuous (rawXor a) :=
  rawXor_cont.comp (continuous_const.prodMk continuous_id)

end
end InvariantsUniversality.Chapter8.ClassHitTests

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section
theorem bitCylinder_center (r : Tape) (n : ℕ) :
    bitCylinder (fun i : Fin n=>r i)=PiNat.cylinder r n := by
  ext t
  exact ⟨fun h=>PiNat.mem_cylinder_iff.mpr fun i hi=>h ⟨i,hi⟩,
    fun h i=>PiNat.mem_cylinder_iff.mp h _ i.isLt⟩

theorem bitCylinder_of_mem {n : ℕ} {a : Fin n→Bool} {r : Tape}
    (h : r∈bitCylinder a) : bitCylinder a=PiNat.cylinder r n := by
  have e : a=(fun i : Fin n=>r i) := funext (fun i=>(h i).symm)
  rw [e,bitCylinder_center]

/-- The raw budget-game schema on the identity map, which is a concrete
instance of ordinary AD for arbitrary terminal subsets of the raw tape. -/
abbrev RawTapeDeterminacy :=
  RawTraceBudgetDetermined (fun r : Tape=>(r : QuotientCarrier Tape))

theorem rawTapeDet_trace (ad : RawTapeDeterminacy) {Y : Type*} (q : Tape→QuotientCarrier Y) :
    RawTraceBudgetDetermined q := by
  intro ρ hρ B v hv h₁
  exact ad ρ hρ (q ⁻¹' B) v hv h₁

theorem rawTapeDet_nullMeasurable (ad : RawTapeDeterminacy) (ρ : Measure Tape) [IsFiniteMeasure ρ]
    (S : Set Tape) : NullMeasurableSet S ρ :=
  rawTraceCompletion_from_concrete_budget_determinacy _ ad ρ inferInstance S

end
end InvariantsUniversality.Chapter8.MissingMass

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.UltrafilterRepresentation
noncomputable section

def rawCylinderBank : Set (Set Tape) :=
  {K | ∃ (n : ℕ) (a : Fin n→Bool), K=bitCylinder a}

theorem rawCylinderBank_basis : IsTopologicalBasis rawCylinderBank := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n,a,rfl⟩
    exact (bitCylinder_isClopen a).2
  · intro r V hr ho
    obtain ⟨n,_,hv⟩ := InvariantsUniversality.JPCube.exists_prefix ho hr 0
    refine ⟨bitCylinder (fun i : Fin n=>r i),⟨n,_,rfl⟩,fun _=>rfl,?_⟩
    rwa [bitCylinder_center]

theorem rawCylinderBank_pi : IsPiSystem rawCylinderBank := by
  rintro _ ⟨n,a,rfl⟩ _ ⟨m,b,rfl⟩ ⟨r,hr,hs⟩
  have an : bitCylinder a=PiNat.cylinder r n := bitCylinder_of_mem hr
  have bm : bitCylinder b=PiNat.cylinder r m := bitCylinder_of_mem hs
  rcases le_total n m with h|h
  · have hsub : bitCylinder b⊆bitCylinder a := by
      rw [an,bm]
      exact PiNat.cylinder_anti r h
    rw [inter_eq_right.mpr hsub]
    exact ⟨m,b,rfl⟩
  · have hsub : bitCylinder a⊆bitCylinder b := by
      rw [an,bm]
      exact PiNat.cylinder_anti r h
    rw [inter_eq_left.mpr hsub]
    exact ⟨n,a,rfl⟩

theorem fair_preimage_raw_flip_null (g : Tape) {A : Set Tape}
    (meas : NullMeasurableSet A fairHaar) : fairHaar (rawXor g ⁻¹' A)=fairHaar A := by
  have e : fairHaar.map (rawXor g)=fairHaar := InvariantsUniversality.JPCube.fairHaar_translate g
  have h : NullMeasurableSet A (fairHaar.map (rawXor g)) := e.symm ▸ meas
  rw [←Measure.map_apply₀ (rawXor_translate_cont g).measurable.aemeasurable h,e]

def wordExtension {n : ℕ} (a : Fin n→Bool) : Tape :=
  fun k=>if h : k<n then a ⟨k,h⟩ else false

theorem flipWord_preimage {n : ℕ} (a b : Fin n→Bool) :
    rawXor (rawXor (wordExtension a) (wordExtension b)) ⁻¹' bitCylinder b=bitCylinder a := by
  ext r
  change (∀ i : Fin n,rawXor (rawXor (wordExtension a) (wordExtension b)) r i=b i) ↔
    ∀ i : Fin n,r i=a i
  have w (i : Fin n) : rawXor (wordExtension a) (wordExtension b) i=
      if a i then !(b i) else b i := by simp [rawXor,wordExtension,i.isLt]
  constructor
  · intro z i
    have h := z i
    change (if rawXor (wordExtension a) (wordExtension b) i then !(r i) else r i)=b i at h
    rw [w] at h
    cases ea : a i <;> cases eb : b i <;> cases er : r i <;> simp_all
  · intro z i
    change (if rawXor (wordExtension a) (wordExtension b) i then !(r i) else r i)=b i
    rw [w,z i]
    cases ea : a i <;> cases eb : b i <;> rfl

theorem finite_flip_zero_one (A : Set Tape) (meas : NullMeasurableSet A fairHaar)
    (invariant : ∀ g : Tape,(∃ n : ℕ,∀ i ≥ n,g i=false) → rawXor g ⁻¹' A=A) :
    fairHaar A=0 ∨ fairHaar A=1 := by
  let η := fairHaar.restrict A
  have equal : η = fairHaar A • fairHaar := by
    apply MeasureTheory.ext_of_generate_finite rawCylinderBank
      ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Tape)=borel _).trans
        rawCylinderBank_basis.borel_eq_generateFrom) rawCylinderBank_pi
    · rintro _ ⟨n,a,rfl⟩
      let C := fun b : Fin n→Bool=>A∩bitCylinder b
      have hm (b) : NullMeasurableSet (C b) fairHaar := meas.inter ((bitCylinder_isClopen b).1.measurableSet.nullMeasurableSet)
      have same (b) : fairHaar (C b)=fairHaar (C a) := by
        let g := rawXor (wordExtension b) (wordExtension a)
        have fin : ∀ i≥n,g i=false := by
          intro i hi
          simp [g,rawXor,wordExtension,not_lt.mpr hi]
        have e : rawXor g ⁻¹' C a=C b := by
          unfold C
          rw [preimage_inter,invariant g ⟨n,fin⟩,flipWord_preimage]
        rw [←e,fair_preimage_raw_flip_null g (hm a)]
      have dj : Pairwise (Disjoint on C) := by
        intro b c h
        apply Set.disjoint_left.mpr
        intro r hb hc
        exact h (funext fun i=>(hb.2 i).symm.trans (hc.2 i))
      have all : (⋃ b,C b)=A := by
        ext r
        constructor
        · intro h
          obtain ⟨b,hb⟩ := mem_iUnion.mp h
          exact hb.1
        · intro hr
          exact mem_iUnion.mpr ⟨fun i=>r i,hr,fun _=>rfl⟩
      have integral : fairHaar A = ((2:ℝ≥0∞)^n) * fairHaar (C a) := by
        rw [←all,measure_iUnion₀ (fun _ _ h=> (dj h).aedisjoint) hm]
        simp only [same,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [Measure.restrict_apply ((bitCylinder_isClopen a).1.measurableSet),
        Measure.smul_apply,smul_eq_mul,inter_comm,show A∩bitCylinder a=C a from rfl,integral]
      simp only [bitCylinder,originalFairPrefix844]
      rw [mul_comm ((2:ℝ≥0∞)^n) _,mul_assoc,ENNReal.mul_inv_cancel
        (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),mul_one]
    · rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  have e : fairHaar A=fairHaar A*fairHaar A := by
    have h := congrArg (fun μ : Measure Tape=>μ A) equal
    rwa [Measure.restrict_apply_self,Measure.smul_apply,smul_eq_mul] at h
  have er := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul] at er
  have eo : (fairHaar A).toReal=0 ∨ (fairHaar A).toReal=1 := by
    have er' : (fairHaar A).toReal*((fairHaar A).toReal-1)=0 := by nlinarith only [er]
    exact (mul_eq_zero.mp er').imp id sub_eq_zero.mp
  exact eo.imp (fun z=>((ENNReal.toReal_eq_zero_iff _).mp z).resolve_right (measure_ne_top _ _))
    (fun z=>(ENNReal.toReal_eq_one_iff _).mp z)

#print axioms finite_flip_zero_one
end
end InvariantsUniversality.Chapter8.UltrafilterRepresentation

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.UltrafilterRepresentation
noncomputable section
theorem nat_ultrafilter_principal (ad : RawTapeDeterminacy) (u : Ultrafilter ℕ) :
    ∃ n, u=pure n := by
  rcases u.le_cofinite_or_eq_pure with f|p
  · let A : Set Tape := {r | {i | r i=true}∈u}
    have ma := rawTapeDet_nullMeasurable ad fairHaar A
    have inv : ∀ g : Tape,(∃ n : ℕ,∀ i ≥ n,g i=false) → rawXor g ⁻¹' A=A := by
      rintro g ⟨n,hn⟩
      have large : Set.Ici n ∈ u := f (by
        rw [Filter.mem_cofinite,compl_Ici]
        exact finite_lt_nat n)
      ext r
      change {i | rawXor g r i=true}∈u ↔ {i | r i=true}∈u
      constructor
      · intro h
        apply mem_of_superset (inter_mem h large)
        intro i hi
        simpa [rawXor,hn i hi.2] using hi.1
      · intro h
        apply mem_of_superset (inter_mem h large)
        intro i hi
        simpa [rawXor,hn i hi.2] using hi.1
    have rev : rawXor (fun _=>true) ⁻¹' A=Aᶜ := by
      ext r
      change {i | rawXor (fun _=>true) r i=true}∈u ↔ {i | r i=true}∉u
      rw [show {i | rawXor (fun _=>true) r i=true}={i | r i=true}ᶜ from by
        ext i; cases h : r i <;> simp [rawXor,h],Ultrafilter.compl_mem_iff_notMem]
    have eq : fairHaar Aᶜ=fairHaar A := by
      rw [←rev,fair_preimage_raw_flip_null _ ma]
    have mass := measure_add_measure_compl₀ ma
    rw [eq,measure_univ] at mass
    rcases finite_flip_zero_one A ma inv with zero|one
    · simp [zero] at mass
    · norm_num [one] at mass
  · exact p

theorem ultrafilter_countable_meets (ad : RawTapeDeterminacy) {Y : Type*} (u : Ultrafilter Y)
    (U : ℕ→Set Y) (hu : ∀ n,U n∈u) : (⋂ n,U n)∈u := by
  classical
  by_contra bad
  let D : Set Y := (⋂ n,U n)ᶜ
  have dl : D∈u := Ultrafilter.compl_mem_iff_notMem.mpr bad
  have witness (y : Y) (h : y∈D) : ∃ n,y∉U n := by
    simpa [D] using h
  let f (y : Y) : ℕ := if h : y∈D then Nat.find (witness y h) else 0
  obtain ⟨n,e⟩ := nat_ultrafilter_principal ad (u.map f)
  have need : f ⁻¹' {n}∈u :=
    Ultrafilter.mem_map.mp (e.symm ▸ (Ultrafilter.mem_pure.mpr (mem_singleton n)))
  obtain ⟨y,⟨hy,hd⟩,hf⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem (hu n) dl) need)
  have eh : f y=n := hf
  have miss : y∉U (f y) := by
    simpa only [f,dite_eq_left hd] using Nat.find_spec (witness y hd)
  exact miss (eh.symm ▸ hy)

end
end InvariantsUniversality.Chapter8.UltrafilterRepresentation


section
open Part
def PFun (α β : Type*) :=
  α → Part β

/-- `α →. β` is notation for the type `PFun α β` of partial functions from `α` to `β`. -/
infixr:25 " →. " => PFun


namespace PFun
variable {α β : Type*}
@[coe]
protected def lift (f : α → β) : α →. β := fun a => Part.some (f a)
instance coe : Coe (α → β) (α →. β) := ⟨PFun.lift⟩
end PFun

namespace Nat

section Rfind

variable (p : ℕ →. Bool)

private def lbp (m n : ℕ) : Prop :=
  m = n + 1 ∧ ∀ k ≤ n, false ∈ p k

private theorem wf_lbp (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom) : WellFounded (lbp p) :=
  ⟨by
    let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (lbp p) k by exact fun a => this _ _ (Nat.le_add_left _ _)
    intro m k kn
    induction m generalizing k with (refine ⟨_, fun y r => ?_⟩; rcases r with ⟨rfl, a⟩)
    | zero => injection mem_unique pn.1 (a _ kn)
    | succ m IH => exact IH _ (by rw [Nat.add_right_comm]; exact kn)⟩

variable (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom)

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a subtype. -/
def rfindX : { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } :=
  suffices ∀ k, (∀ n < k, false ∈ p n) → { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } from
    this 0 fun _ => (Nat.not_lt_zero _).elim
  @WellFounded.fix _ _ (lbp p) (wf_lbp p H)
    (by
      intro m IH al
      have pm : (p m).Dom := by
        rcases H with ⟨n, h₁, h₂⟩
        rcases lt_trichotomy m n with (h₃ | h₃ | h₃)
        · exact h₂ _ h₃
        · rw [h₃]
          exact h₁.fst
        · injection mem_unique h₁ (al _ h₃)
      cases e : (p m).get pm
      · suffices ∀ᵉ k ≤ m, false ∈ p k from IH _ ⟨rfl, this⟩ fun n h => this _ (le_of_lt_succ h)
        intro n h
        rcases h.lt_or_eq_dec with h | h
        · exact al _ h
        · rw [h]
          exact ⟨_, e⟩
      · exact ⟨m, ⟨_, e⟩, al⟩)

end Rfind

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfind (p : ℕ →. Bool) : Part ℕ :=
  ⟨_, fun h => (rfindX p h).1⟩

theorem rfind_spec {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : true ∈ p n :=
  h.snd ▸ (rfindX p h.fst).2.1

theorem rfind_min {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : ∀ {m : ℕ}, m < n → false ∈ p m :=
  @(h.snd ▸ @((rfindX p h.fst).2.2))

@[simp]
theorem rfind_dom {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m < n → (p m).Dom :=
  Iff.rfl

theorem rfind_dom' {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m ≤ n → (p m).Dom :=
  exists_congr fun _ =>
    and_congr_right fun pn =>
      ⟨fun H _ h => (Decidable.eq_or_lt_of_le h).elim (fun e => e.symm ▸ pn.fst) (H _), fun H _ h =>
        H (le_of_lt h)⟩

@[simp]
theorem mem_rfind {p : ℕ →. Bool} {n : ℕ} :
    n ∈ rfind p ↔ true ∈ p n ∧ ∀ {m : ℕ}, m < n → false ∈ p m :=
  ⟨fun h => ⟨rfind_spec h, @rfind_min _ _ h⟩, fun ⟨h₁, h₂⟩ => by
    let ⟨m, hm⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨_, h₁, fun {m} mn => (h₂ mn).fst⟩
    rcases lt_trichotomy m n with (h | h | h)
    · injection mem_unique (h₂ h) (rfind_spec hm)
    · rwa [← h]
    · injection mem_unique h₁ (rfind_min hm h)⟩

end Nat

namespace Nat

/--
The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.
-/
protected inductive RecursiveIn (O : Set (ℕ →. ℕ)) : (ℕ →. ℕ) → Prop
  | zero : Nat.RecursiveIn O fun _ => 0
  | succ : Nat.RecursiveIn O Nat.succ
  | left : Nat.RecursiveIn O fun n => (Nat.unpair n).1
  | right : Nat.RecursiveIn O fun n => (Nat.unpair n).2
  | oracle : ∀ g ∈ O, Nat.RecursiveIn O g
  | pair {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => (Nat.pair <$> f n <*> h n)
  | comp {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => h n >>= f
  | prec {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun p =>
        let (a, n) := Nat.unpair p
        n.rec (f a) fun y IH => do
          let i ← IH
          h (Nat.pair a (Nat.pair y i))
  | rfind {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
      Nat.RecursiveIn O fun a =>
        Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

end Nat

end

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices


private theorem recursiveIn_pointwise_eq {O : Set (ℕ →. ℕ)} {f g : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (he : ∀ n, f n=g n) : Nat.RecursiveIn O g :=
  (funext he : f=g) ▸ h

private theorem recursiveIn_id {O : Set (ℕ →. ℕ)} :
    Nat.RecursiveIn O (fun n=>Part.some n) := by
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair (O:=O) Nat.RecursiveIn.left Nat.RecursiveIn.right)
  intro n
  simp [Seq.seq,Functor.map,Nat.pair_unpair]

/-- Compiles an actual numerical clock register of the form
`n ↦ (input,time)`, whose infinite repetitions are never certified
by a totality test. -/
theorem recursiveIn_iterated_step {O : Set (ℕ →. ℕ)} {step : ℕ→ℕ}
    (hstep : Nat.RecursiveIn O (fun n=>Part.some (step n))) :
    Nat.RecursiveIn O (fun n=>Part.some ((step^[n.unpair.2]) n.unpair.1)) := by
  let h : ℕ→.ℕ := fun n=>Part.some (step n.unpair.2.unpair.2)
  have hr : Nat.RecursiveIn O h := by
    exact recursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp hstep (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)) (fun n=>by simp [h,Bind.bind,Part.bind_some])
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n =
        Part.some ((step^[n]) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n).bind
        (fun i=>h (Nat.pair a (Nat.pair n i))) = _
      rw [ih]
      simp [h,Function.iterate_succ_apply']
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.prec recursiveIn_id hr)
  intro p
  rcases p.unpair with ⟨a,n⟩
  exact he a n

end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev ActualTotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) : Prop :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

namespace ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

theorem id : ActualTotalRecursiveIn O (fun n=>n) := recursiveIn_id
theorem left : ActualTotalRecursiveIn O (fun a=>a.unpair.1) := Nat.RecursiveIn.left
theorem right : ActualTotalRecursiveIn O (fun a=>a.unpair.2) := Nat.RecursiveIn.right
theorem zero : ActualTotalRecursiveIn O (fun _=>0) := Nat.RecursiveIn.zero
theorem succ : ActualTotalRecursiveIn O Nat.succ := Nat.RecursiveIn.succ

theorem comp {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (f ∘ g) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.comp hf hg) (fun x=>by simp [Bind.bind])

theorem pair {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (f n) (g n)) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.pair hf hg) (fun x=>by simp [Seq.seq,Functor.map])

theorem const (a : ℕ) : ActualTotalRecursiveIn O (fun _=>a) := by
  induction a with
  | zero => exact zero
  | succ a ih =>
    change ActualTotalRecursiveIn O (Nat.succ ∘ (fun _ : ℕ=>a))
    exact comp succ ih

theorem pred : ActualTotalRecursiveIn O Nat.pred := by
  have hJ : ActualTotalRecursiveIn O (fun n=>Nat.pair 0 n) := pair zero id
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.2.unpair.1) := comp left right
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec zero hStep) hJ)
  intro n
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n =
      Part.some n.pred := by
    cases n with
    | zero => rfl
    | succ n =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
        (fun i=>Part.some (Nat.pair a (Nat.pair n i)).unpair.2.unpair.1) = _
      have hd (n : ℕ) : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
          (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).Dom := by
        induction n with
        | zero => trivial
        | succ n ih => exact ⟨ih,trivial⟩
      have h : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
          (fun _=>Part.some n) = Part.some n := by
        apply Part.eq_some_iff.mpr
        obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp (hd n)
        exact Part.mem_bind_iff.mpr ⟨i,hi,Part.mem_some _⟩
      simpa only [Nat.unpair_pair,Nat.pred_succ] using h
  simpa [Bind.bind] using he 0 n

theorem sub : ActualTotalRecursiveIn O (fun a=>a.unpair.1-a.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step pred)
  intro a
  have he (first second : ℕ) : (Nat.pred^[second]) first=first-second := by
    induction second with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change (first-n)-1=first-(n+1)
      omega
  exact congrArg Part.some (he a.unpair.1 a.unpair.2)

end ActualTotalRecursiveIn
end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

/-- Total arithmetic branch, choosing the first of two numeric
registers iff the independent test register is zero. -/
theorem chooseZero : ActualTotalRecursiveIn O
    (fun n=>if n.unpair.2=0 then n.unpair.1.unpair.1 else n.unpair.1.unpair.2) := by
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.1.unpair.2) := comp right left
  have hPrec := Nat.RecursiveIn.prec (show ActualTotalRecursiveIn O _ from left) hStep
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n =
        Part.some (if n=0 then a.unpair.1 else a.unpair.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n).bind
          (fun _=>Part.some a.unpair.2) = _
      simp [ih]
  apply recursiveIn_pointwise_eq hPrec
  intro z
  cases hz : z.unpair with
  | mk a n =>
    simp only [hz]
    simpa only [Bind.bind,Nat.unpair_pair] using he a n

theorem branchZero {test f g : ℕ→ℕ} (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=0 then f n else g n) := by
  apply recursiveIn_pointwise_eq (comp chooseZero (pair (pair hf hg) ht))
  intro n
  simp

theorem lessThan {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if f n<g n then 1 else 0) := by
  have hsub : ActualTotalRecursiveIn O (fun n=>g n-f n) := by
    apply recursiveIn_pointwise_eq (comp sub (pair hg hf))
    intro n
    simp
  apply recursiveIn_pointwise_eq (branchZero hsub zero (const 1))
  intro n
  by_cases h : f n<g n
  · have hne : g n-f n≠0 := by omega
    simp [h,hne]
  · have he : g n-f n=0 := by omega
    simp [h,he]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

def constDivModStep (base x : ℕ) : ℕ :=
  let (q,r) := x.unpair
  if r+1<base then Nat.pair q (r+1) else Nat.pair (q+1) 0

theorem constDivModStep_recursive (base : ℕ) :
    ActualTotalRecursiveIn O (constDivModStep base) := by
  have hSuccL : ActualTotalRecursiveIn O (fun n=>n.unpair.1+1) := comp succ left
  have hSuccR : ActualTotalRecursiveIn O (fun n=>n.unpair.2+1) := comp succ right
  apply recursiveIn_pointwise_eq
    (branchZero (lessThan hSuccR (const base)) (pair hSuccL zero) (pair left hSuccR))
  intro x
  cases h : x.unpair with
  | mk q r =>
    by_cases hh : r+1<base
    · simp [constDivModStep,h,hh]
    · simp [constDivModStep,h,hh]

theorem constDivModStep_exact {base : ℕ} (hb : 0<base) (n : ℕ) :
    ((constDivModStep base)^[n]) (Nat.pair 0 0)=Nat.pair (n/base) (n%base) := by
  induction n with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have h := Nat.mod_add_div n base
    have hr := Nat.mod_lt n hb
    have he : n+1=(n%base+1)+base*(n/base) := by omega
    by_cases ht : n%base+1<base
    · have hm : (n+1)%base=n%base+1 := by
        rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
      have hq : (n+1)/base=n/base := by
        rw [he,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ht,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]
    · have hh : n%base+1=base := by omega
      have hN : n+1=0+base*(n/base+1) := by
        rw [he,hh,Nat.mul_add,Nat.mul_one,Nat.zero_add,Nat.add_comm]
      have hm : (n+1)%base=0 := by rw [hN,Nat.add_mul_mod_self_left,Nat.zero_mod]
      have hq : (n+1)/base=n/base+1 := by rw [hN,Nat.add_mul_div_left _ _ hb,Nat.zero_div,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]

theorem constDivMod {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (n/base) (n%base)) := by
  apply recursiveIn_pointwise_eq (comp (recursiveIn_iterated_step (constDivModStep_recursive base))
    (pair (const (Nat.pair 0 0)) id))
  intro n
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (constDivModStep_exact h n)

theorem divideConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n/base) := by
  apply recursiveIn_pointwise_eq (comp left (constDivMod h))
  intro n
  simp

theorem modConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n%base) := by
  apply recursiveIn_pointwise_eq (comp right (constDivMod h))
  intro n
  simp

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
variable {O : Set (ℕ→.ℕ)}

theorem add : ActualTotalRecursiveIn O (fun n=>n.unpair.1+n.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step succ)
  intro n
  have hh (a k : ℕ) : (Nat.succ^[k]) a=a+k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  exact congrArg Part.some (hh _ _)

theorem sum {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n+g n) := by
  apply recursiveIn_pointwise_eq (comp add (pair hf hg))
  intro n
  simp

theorem diff {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n-g n) := by
  apply recursiveIn_pointwise_eq (comp sub (pair hf hg))
  intro n
  simp

theorem mulConst (a : ℕ) : ActualTotalRecursiveIn O (fun n=>a*n) := by
  have ht := sum (const (O:=O) a) id
  apply recursiveIn_pointwise_eq (comp (recursiveIn_iterated_step ht) (pair zero id))
  intro n
  have hh (k : ℕ) : ((fun n=>a+n)^[k]) 0=a*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Nat.mul_succ,Nat.add_comm]
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (hh _)

theorem branchEqConst {test f g : ℕ→ℕ} (a : ℕ) (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=a then f n else g n) := by
  apply recursiveIn_pointwise_eq
    (branchZero (sum (diff ht (const a)) (diff (const a) ht)) hf hg)
  intro n
  by_cases h : test n=a
  · simp [h]
  · have hh : test n-a+(a-test n)≠0 := by omega
    change Part.some (if test n-a+(a-test n)=0 then f n else g n)=
      Part.some (if test n=a then f n else g n)
    rw [ite_eq_right hh,ite_eq_right h]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open Set Part
open InvariantsUniversality.JPCube (Cantor)
def physicalTapeOracle (x : Cantor) : ℕ→.ℕ := fun i=>Part.some (x i).toNat

def physicalTapeReducesTo (x y : Cantor) : Prop :=
  Nat.RecursiveIn ({physicalTapeOracle y} : Set (ℕ→.ℕ)) (physicalTapeOracle x)

private theorem physicalRecursiveIn_subst {O Q : Set (ℕ→.ℕ)} {f : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (hq : ∀ g∈O,Nat.RecursiveIn Q g) :
    Nat.RecursiveIn Q f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hq g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih

theorem physicalTapeReducesTo_trans {x y z : Cantor}
    (hx : physicalTapeReducesTo x y) (hy : physicalTapeReducesTo y z) :
    physicalTapeReducesTo x z := by
  apply physicalRecursiveIn_subst hx
  intro g hg
  have he : g=physicalTapeOracle y := hg
  exact he.symm ▸ hy

end InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Function
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Part

namespace InvariantsUniversality.Chapter8.DegreeObstructions

def tapeNat (x : Tape) : ℕ→ℕ := fun n=>(x n).toNat

abbrev TotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

abbrev tapeOracle (x : Tape) : Set (ℕ→.ℕ) := {fun n=>Part.some (tapeNat x n)}

def ActualTuringLe (x y : Tape) : Prop := TotalRecursiveIn (tapeOracle y) (tapeNat x)

theorem ActualTuringLe.refl (x : Tape) : ActualTuringLe x x := Nat.RecursiveIn.oracle _ rfl

theorem ActualTuringLe.trans {x y z : Tape} (xy : ActualTuringLe x y)
    (yz : ActualTuringLe y z) : ActualTuringLe x z :=
  physicalTapeReducesTo_trans xy yz

def actualDegreeSetoid : Setoid Tape where
  r x y := ActualTuringLe x y ∧ ActualTuringLe y x
  iseqv := ⟨fun x=>⟨ActualTuringLe.refl x,ActualTuringLe.refl x⟩,
    fun h=>⟨h.2,h.1⟩,fun h g=>⟨h.1.trans g.1,g.2.trans h.2⟩⟩

abbrev ActualDegrees := Quotient actualDegreeSetoid

def actualDegree (x : Tape) : QuotientCarrier ActualDegrees := Quotient.mk actualDegreeSetoid x

theorem actualDegree_surjective : Surjective actualDegree := Quotient.mk_surjective

theorem actualDegree_eq_iff (x y : Tape) :
    actualDegree x=actualDegree y ↔ ActualTuringLe x y ∧ ActualTuringLe y x := Quotient.eq
end InvariantsUniversality.Chapter8.DegreeObstructions

open Set Function MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Chapter8.OrdinaryAD

abbrev StrategyI (X Y : Type) := (n : ℕ) → (Fin n → Y) → X
abbrev StrategyII (X Y : Type) := (n : ℕ) → (Fin (n+1) → X) → Y

def playI {X Y : Type} (s : StrategyI X Y) (y : ℕ → Y) (n : ℕ) : X × Y :=
  (s n (fun i => y i), y n)

def playII {X Y : Type} (s : StrategyII X Y) (x : ℕ → X) (n : ℕ) : X × Y :=
  (x n, s n (fun i => x i))

def Determined {X Y : Type} (P : (ℕ → X × Y) → Prop) : Prop :=
  (∃ s : StrategyI X Y, ∀ y, P (playI s y)) ∨
    ∃ s : StrategyII X Y, ∀ x, ¬ P (playII s x)

def flatten (z : ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then (z (n/2)).1 else (z (n/2)).2

def groupRounds (z : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := (z (2*n),z (2*n+1))

@[simp] theorem groupRounds_flatten (z : ℕ → ℕ × ℕ) : groupRounds (flatten z) = z := by
  funext n
  have h₀ : 2*n % 2 = 0 := by omega
  have q₀ : 2*n / 2 = n := by omega
  have q₁ : (2*n+1) / 2 = n := by omega
  simp [groupRounds,flatten,h₀,q₀,q₁]

/-- Ordinary AD: every arbitrary subset of Baire space is an alternating
natural-move payoff. Strategies can use the opponent's finite history since
their own previous actions are recursively recovered from it. -/
def NaturalAD : Prop := ∀ W : Set (ℕ → ℕ), Determined (fun z => flatten z ∈ W)

theorem naturalAD_rounds (ad : NaturalAD) (P : (ℕ → ℕ × ℕ) → Prop) : Determined P := by
  simpa only [Set.mem_ofPred_eq, groupRounds_flatten] using
    ad {w | P (groupRounds w)}

private theorem determined_transport (ad : NaturalAD)
    {X Y : Type} (eX : X → ℕ) (dX : ℕ → X) (hX : LeftInverse dX eX)
    (eY : Y → ℕ) (dY : ℕ → Y) (hY : LeftInverse dY eY)
    (P : (ℕ → X × Y) → Prop) : Determined P := by
  rcases naturalAD_rounds ad (fun z => P (fun n => (dX (z n).1, dY (z n).2))) with ⟨s, hs⟩ | ⟨s, hs⟩
  · let t : StrategyI X Y := fun n y => dX (s n (fun i => eY (y i)))
    refine Or.inl ⟨t, fun y => ?_⟩
    let yn : ℕ → ℕ := fun n => eY (y n)
    have he : (fun n => (dX (playI s yn n).1,dY (playI s yn n).2)) = playI t y := by
      funext n
      exact Prod.ext rfl (hY (y n))
    exact he ▸ hs yn
  · let t : StrategyII X Y := fun n x => dY (s n (fun i => eX (x i)))
    refine Or.inr ⟨t, fun x => ?_⟩
    let xn : ℕ → ℕ := fun n => eX (x n)
    have he : (fun n => (dX (playII s xn n).1,dY (playII s xn n).2)) = playII t x := by
      funext n
      exact Prod.ext (hX (x n)) rfl
    exact he ▸ hs xn

theorem determined_encodable (ad : NaturalAD) {X Y : Type}
    [Encodable X] [Encodable Y] (x₀ : X) (y₀ : Y)
    (P : (ℕ → X × Y) → Prop) : Determined P := by
  exact determined_transport ad Encodable.encode
    (fun n => (Encodable.decode n).getD x₀) (fun x => by simp)
    Encodable.encode (fun n => (Encodable.decode n).getD y₀) (fun y => by simp) P

def history {X : Type} (x : ℕ → X) (n : ℕ) : List X :=
  List.ofFn (fun i : Fin n => x i)

@[simp] theorem history_zero {X : Type} (x : ℕ → X) : history x 0 = [] := by
  simp [history]

@[simp] theorem history_succ {X : Type} (x : ℕ → X) (n : ℕ) :
    history x (n+1) = history x n ++ [x n] := by
  simp only [history, List.ofFn_succ', List.concat_eq_append]
  rfl

@[simp] theorem history_length {X : Type} (x : ℕ → X) (n : ℕ) :
    (history x n).length = n := List.length_ofFn


def FullHistoryNaturalAD : Prop :=
  ∀ W : Set (ℕ → ℕ),
    (∃ s : List (ℕ × ℕ) → ℕ, ∀ z : ℕ → ℕ × ℕ,
      (∀ n, (z n).1 = s (history z n)) → flatten z ∈ W) ∨
    ∃ s : List (ℕ × ℕ) → ℕ → ℕ, ∀ z : ℕ → ℕ × ℕ,
      (∀ n, (z n).2 = s (history z n) (z n).1) → flatten z ∉ W

private def fullHistI (s : List (ℕ × ℕ) → ℕ) (y : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => fullHistI s y n ++ [(s (fullHistI s y n), y n)]

private def fullHistII (s : List (ℕ × ℕ) → ℕ → ℕ) (x : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => fullHistII s x n ++ [(x n, s (fullHistII s x n) (x n))]

private theorem fullHistI_congr (s : List (ℕ × ℕ) → ℕ) {y y' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, y j = y' j) : fullHistI s y n = fullHistI s y' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullHistI, fullHistI, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

private theorem fullHistII_congr (s : List (ℕ × ℕ) → ℕ → ℕ) {x x' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, x j = x' j) : fullHistII s x n = fullHistII s x' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullHistII, fullHistII, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

private def padNat {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : k < n then w ⟨k,h⟩ else 0

theorem naturalAD_of_fullHistory (ad : FullHistoryNaturalAD) : NaturalAD := by
  intro W
  rcases ad W with ⟨S,hS⟩ | ⟨S,hS⟩
  · let s : StrategyI ℕ ℕ := fun n w => S (fullHistI S (padNat w) n)
    refine Or.inl ⟨s, fun y => hS (playI s y) ?_⟩
    have read (n : ℕ) : (playI s y n).1 = S (fullHistI S y n) := by
      change S (fullHistI S (padNat (fun i : Fin n => y i)) n) = _
      rw [fullHistI_congr S (y := padNat (fun i : Fin n => y i)) (y' := y)
        (fun j hj => by simp only [padNat, dite_eq_left hj])]
    have exactHistory (n : ℕ) : history (playI s y) n = fullHistI S y n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, fullHistI, ih]
        exact congrArg (fun a => fullHistI S y n ++ [(a,y n)]) (read n)
    exact fun n => (read n).trans (congrArg S (exactHistory n).symm)
  · let s : StrategyII ℕ ℕ := fun n w => S (fullHistII S (padNat w) n) (w (Fin.last n))
    refine Or.inr ⟨s, fun x => hS (playII s x) ?_⟩
    have read (n : ℕ) : (playII s x n).2 = S (fullHistII S x n) (x n) := by
      change S (fullHistII S (padNat (fun i : Fin (n+1) => x i)) n) (x n) = _
      rw [fullHistII_congr S (x := padNat (fun i : Fin (n+1) => x i)) (x' := x)
        (fun j hj => by simp only [padNat, dite_eq_left (hj.trans (Nat.lt_succ_self n))])]
    have exactHistory (n : ℕ) : history (playII s x) n = fullHistII S x n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, fullHistII, ih]
        exact congrArg (fun b => fullHistII S x n ++ [(x n,b)]) (read n)
    exact fun n => (read n).trans (congrArg (fun H => S H (x n)) (exactHistory n).symm)

abbrev LegalI (X Y : Type) := List (X × Y) → X → Prop
abbrev LegalII (X Y : Type) := List (X × Y) → X → Y → Prop

def Before {X Y : Type} (I : LegalI X Y) (J : LegalII X Y)
    (z : ℕ → X × Y) (n : ℕ) : Prop :=
  ∀ j < n, I (history z j) (z j).1 ∧ J (history z j) (z j).1 (z j).2

/-- The first illegal move loses immediately; if all moves are legal, use P. -/
def guardedPayoff {X Y : Type} (I : LegalI X Y) (J : LegalII X Y)
    (P : (ℕ → X × Y) → Prop) (z : ℕ → X × Y) : Prop :=
  (∃ k, Before I J z k ∧ I (history z k) (z k).1 ∧ ¬ J (history z k) (z k).1 (z k).2) ∨
    (∀ n, I (history z n) (z n).1 ∧ J (history z n) (z n).1 (z n).2) ∧ P z

theorem guarded_I_legal {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : guardedPayoff I J P z)
    {n : ℕ} (h : Before I J z n) : I (history z n) (z n).1 := by
  rcases win with ⟨k,hk,hi,hj⟩ | ⟨all,_⟩
  · rcases lt_trichotomy k n with lt | he | gt
    · exact (hj (h k lt).2).elim
    · simpa only [he] using hi
    · exact (hk n gt).1
  · exact (all n).1

theorem guarded_II_legal {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : ¬ guardedPayoff I J P z)
    {n : ℕ} (h : Before I J z n) (hi : I (history z n) (z n).1) :
    J (history z n) (z n).1 (z n).2 := by
  by_contra hj
  exact win (Or.inl ⟨n,h,hi,hj⟩)

theorem guarded_I_payoff {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : guardedPayoff I J P z)
    (hj : ∀ n, J (history z n) (z n).1 (z n).2) : P z := by
  rcases win with ⟨k,_,_,hn⟩ | ⟨_,ok⟩
  · exact (hn (hj k)).elim
  · exact ok

theorem guarded_II_payoff {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : ¬ guardedPayoff I J P z)
    (all : ∀ n, I (history z n) (z n).1 ∧ J (history z n) (z n).1 (z n).2) :
    ¬ P z := fun h => win (Or.inr ⟨all,h⟩)

private def claimPair : Claim ≃ ℚ × ℚ where
  toFun c := (c false,c true)
  invFun p b := if b then p.2 else p.1
  left_inv c := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

local instance : Encodable Claim := Encodable.ofEquiv _ claimPair

private def asRound (p : Claim × Bool) : Round := ⟨p.1,p.2⟩

private def rawHistory (z : ℕ → Claim × Bool) (n : ℕ) : History :=
  (history z n).map asRound

@[simp] private theorem rawHistory_succ (z : ℕ → Claim × Bool) (n : ℕ) :
    rawHistory z (n+1) = rawHistory z n ++ [asRound (z n)] := by
  simp [rawHistory]

private def budgetI (ρ : Measure Tape) (v : ℚ) : LegalI Claim Bool :=
  fun H c => LegalClaim ρ v (H.map asRound) c

private def budgetII : LegalII Claim Bool := fun _ c b => 0 < c b

private def Iread (s : StrategyI Claim Bool) (H : History) : Claim :=
  s H.length (fun i => H[(i : ℕ)].answer)

private def IIread (s : StrategyII Claim Bool) (H : History) (c : Claim) : Bool :=
  s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].ask else c)

private def extendHistory {A : Type} (H : History) (f : Round → A) (d : A)
    (n : ℕ) : A :=
  if h : n < H.length then f H[n] else d

@[simp] private theorem extendHistory_prefix {A : Type} (H : History) (f : Round → A)
    (d : A) : history (extendHistory H f d) H.length = H.map f := by
  simp only [history, extendHistory, Fin.isLt, dite_eq_left]
  exact List.ofFn_getElem_eq_map H f

private theorem prefix_values {A : Type} {H : History} {p : ℕ → A} {f : Round → A}
    (hp : history p H.length = H.map f) :
    (fun i : Fin H.length => p i) = (fun i : Fin H.length => f H[(i : ℕ)]) := by
  apply List.ofFn_injective
  exact hp.trans (List.ofFn_getElem_eq_map H f).symm

private theorem prefix_append_values {A : Type} {H : History} {r : Round}
    {p : ℕ → A} {f : Round → A}
    (hp : history p (H++[r]).length = (H++[r]).map f) :
    history p H.length = H.map f ∧ p H.length = f r := by
  have h : history p H.length ++ [p H.length] = H.map f ++ [f r] := by
    simpa only [List.length_append, List.length_singleton, history_succ, List.map_append,
      List.map_cons, List.map_nil] using hp
  obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp)
  exact ⟨h₁,(List.cons.inj h₂).1⟩

private theorem I_move {s : StrategyI Claim Bool} {H : History} {p : Tape}
    (hp : history p H.length = H.map Round.answer) :
    (playI s p H.length).1 = Iread s H := by
  unfold playI Iread
  rw [prefix_values hp]

private theorem II_move {s : StrategyII Claim Bool} {H : History}
    {p : ℕ → Claim} {c : Claim}
    (hp : history p H.length = H.map Round.ask) (hc : p H.length = c) :
    (playII s p H.length).2 = IIread s H c := by
  unfold playII IIread
  change s H.length (fun i => p i) =
    s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].ask else c)
  congr 1
  funext i
  by_cases hi : (i : ℕ) < H.length
  · rw [dite_eq_left hi]
    exact congrFun (prefix_values hp) ⟨i,hi⟩
  · rw [dite_eq_right hi]
    have ei : (i : ℕ) = H.length := by have := i.isLt; omega
    rw [ei, hc]

private theorem raw_prefix_I (ρ : Measure Tape) (v : ℚ) (s : StrategyI Claim Bool)
    (p : Tape) {H : History} (ok : LegalFollowing ρ v (AgreesI (Iread s)) H)
    (hp : history p H.length = H.map Round.answer) :
    rawHistory (playI s p) H.length = H ∧ Before (budgetI ρ v) budgetII (playI s p) H.length := by
  induction ok with
  | nil => simp [rawHistory,Before]
  | @append H c b old hi hj ha ih =>
    change c = Iread s H at ha
    obtain ⟨hprefix,hb⟩ := prefix_append_values hp
    obtain ⟨hH,hbefore⟩ := ih hprefix
    have first : (playI s p H.length).1 = c := (I_move hprefix).trans ha.symm
    have second : (playI s p H.length).2 = b := hb
    refine ⟨?_,?_⟩
    · simp only [List.length_append, List.length_singleton,rawHistory_succ,hH,asRound,first,second]
    · intro j hj'
      rw [List.length_append,List.length_singleton] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | e
      · exact hbefore j lt
      · subst j
        refine ⟨?_, by simpa only [budgetII, first, second] using hj⟩
        change LegalClaim ρ v (rawHistory (playI s p) H.length) (playI s p H.length).1
        rwa [hH, first]

private theorem raw_prefix_II (ρ : Measure Tape) (v : ℚ) (s : StrategyII Claim Bool)
    (p : ℕ → Claim) {H : History} (ok : LegalFollowing ρ v (AgreesII (IIread s)) H)
    (hp : history p H.length = H.map Round.ask) :
    rawHistory (playII s p) H.length = H ∧ Before (budgetI ρ v) budgetII (playII s p) H.length := by
  induction ok with
  | nil => simp [rawHistory,Before]
  | @append H c b old hi hj ha ih =>
    change b = IIread s H c at ha
    obtain ⟨hprefix,hc⟩ := prefix_append_values hp
    obtain ⟨hH,hbefore⟩ := ih hprefix
    have first : (playII s p H.length).1 = c := hc
    have second : (playII s p H.length).2 = b := (II_move hprefix hc).trans ha.symm
    refine ⟨?_,?_⟩
    · simp only [List.length_append, List.length_singleton,rawHistory_succ,hH,asRound,first,second]
    · intro j hj'
      rw [List.length_append,List.length_singleton] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | e
      · exact hbefore j lt
      · subst j
        refine ⟨?_, by simpa only [budgetII, first, second] using hj⟩
        change LegalClaim ρ v (rawHistory (playII s p) H.length) (playII s p H.length).1
        rwa [hH, first]

private theorem transcript_claims {x : Tape} {H : ℕ → History}
    (step : ∀ n, ∃ c : Claim, H (n+1) = H n ++ [⟨c,x n⟩]) :
    ∃ c : ℕ → Claim, ∀ n, H (n+1) = H n ++ [⟨c n,x n⟩] := by
  let c (n : ℕ) : Claim := (H (n+1)).getLast?.elim (fun _ => 0) Round.ask
  refine ⟨c, fun n => ?_⟩
  obtain ⟨u,hu⟩ := step n
  have eq : c n = u := by
    change (H (n+1)).getLast?.elim (fun _ => 0) Round.ask = u
    rw [hu,List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rwa [eq]

private theorem transcript_reads {f : Type} (read : Round → f) {H : ℕ → History}
    {w : ℕ → f} {r : ℕ → Round} (h₀ : H 0 = [])
    (step : ∀ n, H (n+1) = H n ++ [r n]) (read_step : ∀ n, read (r n) = w n) :
    ∀ n, (H n).length = n ∧ history w n = (H n).map read := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih => simp only [step n, List.length_append, List.length_singleton, ih.1,
      history_succ, List.map_append, List.map_cons, List.map_nil, ih.2, read_step n, and_self]

theorem budgetGameDetermined_of_naturalAD (ad : NaturalAD)
    (ρ : Measure Tape) (v : ℚ) (A : Set Tape) : BudgetGameDetermined ρ v A := by
  let I := budgetI ρ v
  let J := budgetII
  let P : (ℕ → Claim × Bool) → Prop := fun z => (fun n => (z n).2) ∈ A
  rcases determined_encodable ad (fun _ : Bool => (0 : ℚ)) false (guardedPayoff I J P) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨Iread s, ?_, ?_⟩
    · intro H ok
      let p := extendHistory H Round.answer false
      have hp : history p H.length = H.map Round.answer := extendHistory_prefix ..
      obtain ⟨hH,hbefore⟩ := raw_prefix_I ρ v s p ok hp
      have this := guarded_I_legal (hs p) hbefore
      change LegalClaim ρ v (rawHistory (playI s p) H.length) (playI s p H.length).1 at this
      rwa [hH, I_move hp] at this
    · intro x H play
      obtain ⟨c,hc⟩ := transcript_claims (fun n => (play.2 n).2)
      have reads := transcript_reads Round.answer play.1 hc (fun n => rfl)
      have all (n : ℕ) : Before I J (playI s x) n := by
        have hp : history x (H n).length = (H n).map Round.answer := by
          rw [(reads n).1]; exact (reads n).2
        simpa only [(reads n).1] using (raw_prefix_I ρ v s x (play.2 n).1 hp).2
      exact guarded_I_payoff (hs x) (fun n => (all (n+1) n (Nat.lt_succ_self n)).2)
  · refine Or.inr ⟨IIread s, ?_, ?_⟩
    · intro H ok c legal
      let E : History := H ++ [⟨c,false⟩]
      let p := extendHistory E Round.ask (fun _ => 0)
      have hp : history p E.length = E.map Round.ask := extendHistory_prefix ..
      obtain ⟨hpre,hc⟩ := prefix_append_values hp
      obtain ⟨hH,hbefore⟩ := raw_prefix_II ρ v s p ok hpre
      have first : (playII s p H.length).1 = c := hc
      have hi : I (history (playII s p) H.length) (playII s p H.length).1 := by
        change LegalClaim ρ v (rawHistory (playII s p) H.length) (playII s p H.length).1
        rwa [hH, first]
      have this := guarded_II_legal (hs p) hbefore hi
      simpa only [J,budgetII,first,II_move hpre hc] using this
    · intro x H play
      obtain ⟨c,hc⟩ := transcript_claims (fun n => (play.2 n).2)
      have reads := transcript_reads Round.ask play.1 hc (fun n => rfl)
      have matchHist (n : ℕ) : rawHistory (playII s c) n = H n ∧
          Before I J (playII s c) n := by
        have hp : history c (H n).length = (H n).map Round.ask := by
          rw [(reads n).1]; exact (reads n).2
        simpa only [(reads n).1] using raw_prefix_II ρ v s c (play.2 n).1 hp
      have eqBits : (fun n => (playII s c n).2) = x := by
        funext n
        have eq := (matchHist (n+1)).1
        rw [rawHistory_succ, (matchHist n).1, hc n] at eq
        exact congrArg Round.answer (List.cons.inj (List.append_cancel_left eq)).1
      have no := guarded_II_payoff (hs c) (fun n => (matchHist (n+1)).2 n (Nat.lt_succ_self n))
      change (fun n => (playII s c n).2) ∉ A at no
      rwa [eqBits] at no

theorem rawTapeDeterminacy_of_naturalAD (ad : NaturalAD) : RawTapeDeterminacy := by
  intro ρ _ A v _ _
  exact budgetGameDetermined_of_naturalAD ad ρ v _

end InvariantsUniversality.Chapter8.OrdinaryAD


open Set Function Part

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

private inductive OracleCountCode where
  | leaf : ℕ → OracleCountCode
  | fork : ℕ → OracleCountCode → OracleCountCode → OracleCountCode
  | search : OracleCountCode → OracleCountCode

private def packCountCode : OracleCountCode → ℕ
  | .leaf n => 3 * n
  | .fork n a b => 3 * Nat.pair n (Nat.pair (packCountCode a) (packCountCode b)) + 1
  | .search a => 3 * packCountCode a + 2

private theorem packCountCode_injective : Injective packCountCode := by
  intro x
  induction x with
  | leaf n =>
    intro y h
    cases y with
    | leaf m =>
      simp only [packCountCode] at h
      have : n = m := by omega
      exact congrArg OracleCountCode.leaf this
    | fork _ _ _ => simp only [packCountCode] at h; omega
    | search _ => simp only [packCountCode] at h; omega
  | fork n a b ia ib =>
    intro y h
    cases y with
    | leaf _ => simp only [packCountCode] at h; omega
    | search _ => simp only [packCountCode] at h; omega
    | fork m c d =>
      simp only [packCountCode] at h
      have eq : Nat.pair n (Nat.pair (packCountCode a) (packCountCode b)) =
          Nat.pair m (Nat.pair (packCountCode c) (packCountCode d)) := by omega
      obtain ⟨hm, hcd⟩ := Nat.pair_eq_pair.mp eq
      obtain ⟨hc, hd⟩ := Nat.pair_eq_pair.mp hcd
      rw [hm, ia hc, ib hd]
  | search a ia =>
    intro y h
    cases y with
    | leaf _ => simp only [packCountCode] at h; omega
    | fork _ _ _ => simp only [packCountCode] at h; omega
    | search b =>
      simp only [packCountCode] at h
      have : packCountCode a = packCountCode b := by omega
      exact congrArg OracleCountCode.search (ia this)

private def runCountCode (p : ℕ →. ℕ) : OracleCountCode → (ℕ →. ℕ)
  | .leaf 0 => fun _ => 0
  | .leaf 1 => Nat.succ
  | .leaf 2 => fun n => (Nat.unpair n).1
  | .leaf 3 => fun n => (Nat.unpair n).2
  | .leaf (_+4) => p
  | .fork 0 f h => fun n => Nat.pair <$> runCountCode p f n <*> runCountCode p h n
  | .fork 1 f h => fun n => runCountCode p h n >>= runCountCode p f
  | .fork (_+2) f h => fun s =>
    let (a,n) := Nat.unpair s
    n.rec (runCountCode p f a) (fun y ih => do
      let i ← ih
      runCountCode p h (Nat.pair a (Nat.pair y i)))
  | .search f => fun a => Nat.rfind (fun n => (fun m => m = 0) <$> runCountCode p f (Nat.pair a n))

private theorem recursiveIn_countCode (p : ℕ →. ℕ) {f : ℕ →. ℕ}
    (h : Nat.RecursiveIn {p} f) : f ∈ Set.range (runCountCode p) := by
  induction h with
  | zero => exact ⟨.leaf 0, rfl⟩
  | succ => exact ⟨.leaf 1, rfl⟩
  | left => exact ⟨.leaf 2, rfl⟩
  | right => exact ⟨.leaf 3, rfl⟩
  | oracle g hg =>
    have e : g = p := Set.mem_singleton_iff.mp hg
    subst g
    exact ⟨.leaf 4, rfl⟩
  | pair _ _ hf hg =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    exact ⟨.fork 0 a b, rfl⟩
  | comp _ _ hf hg =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    exact ⟨.fork 1 a b, rfl⟩
  | prec _ _ hf hg =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    exact ⟨.fork 2 a b, rfl⟩
  | rfind _ ih =>
    obtain ⟨a,rfl⟩ := ih
    exact ⟨.search a,rfl⟩

theorem native_single_total_oracle_recursive_functions_countable (p : ℕ →. ℕ) :
    {f : ℕ →. ℕ | Nat.RecursiveIn {p} f}.Countable := by
  let _ : Countable OracleCountCode := packCountCode_injective.countable
  exact (Set.countable_range (runCountCode p)).mono (fun _ h => recursiveIn_countCode p h)

#print axioms native_single_total_oracle_recursive_functions_countable

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery



open Set Filter
open scoped Topology

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

theorem closed_representative_of_good_extensions
    {X Y : Type*} [TopologicalSpace X]
    (q : X → Y) (K : Set (ℕ → X)) (hK : IsClosed K)
    (d : ℕ → Y) (good : ∀ n : ℕ, (Fin n → X) → Prop)
    (empty_good : good 0 Fin.elim0)
    (realizes : ∀ n (a : Fin n → X), good n a →
      ∃ w ∈ K, ∀ i : Fin n, w i = a i)
    (hStep : ∀ n (a : Fin n → X), good n a →
      (∀ i : Fin n, q (a i) = d i) →
      ∃ b : X, q b = d n ∧ good (n + 1) (Fin.snoc a b)) :
    ∃ w ∈ K, ∀ i, q (w i) = d i := by
  classical
  let Prefix (n : ℕ) := {a : Fin n → X // good n a ∧ ∀ i : Fin n, q (a i) = d i}
  let extend (n : ℕ) (a : Prefix n) := hStep n a.1 a.2.1 a.2.2
  let step (n : ℕ) (a : Prefix n) : Prefix (n + 1) := by
    refine ⟨Fin.snoc a.1 (extend n a).choose, (extend n a).choose_spec.2, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last, Fin.val_last] using (extend n a).choose_spec.1
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using a.2.2 j
  let path : ∀ n, Prefix n :=
    Nat.rec ⟨Fin.elim0, empty_good, fun i => Fin.elim0 i⟩ step
  have unfoldPath (n : ℕ) : (path (n+1)).1 = Fin.snoc (path n).1 (extend n (path n)).choose := rfl
  let x : ℕ → X := fun n => (path (n+1)).1 (Fin.last n)
  have path_read : ∀ (n : ℕ) (i : Fin n), (path n).1 i = x i := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases rfl (fun j => ?_) i
      rw [unfoldPath, Fin.snoc_castSucc]
      exact ih j
  have each (n : ℕ) := realizes n (path n).1 (path n).2.1
  let w : ℕ → ℕ → X := fun n => (each n).choose
  have h₁ : Tendsto w atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    let j : Fin n := ⟨i, Nat.lt_of_succ_le hn⟩
    exact (((each n).choose_spec.2 j).trans (path_read n j)).symm
  refine ⟨x, hK.mem_of_tendsto h₁ (Eventually.of_forall fun n => (each n).choose_spec.1), ?_⟩
  intro n
  exact (path (n+1)).2.2 (Fin.last n)

#print axioms closed_representative_of_good_extensions

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Filter Function

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

noncomputable section

def initialUltrafilter {Y : Type*} (W : ℕ → Ultrafilter Y) :
    (n : ℕ) → Ultrafilter (Fin n → Y)
  | 0 => pure Fin.elim0
  | n+1 => (initialUltrafilter W n).bind
      (fun d => (W n).map (fun y => Fin.snoc d y))

def everyGoodRepExtends {X Y : Type*} (q : X → Y)
    (good : ∀ n : ℕ, (Fin n → X) → Prop) (n : ℕ) : Set (Fin (n+1) → Y) :=
  {t | ∀ (a : Fin n → X), good n a →
    (∀ i : Fin n, q (a i) = t i.castSucc) →
    ∃ b : X, q b = t (Fin.last n) ∧ good (n+1) (Fin.snoc a b)}

theorem everyGoodRepExtends_full
    {X Y : Type*} (q : X → Y) (W : ℕ → Ultrafilter Y)
    (hcount : ∀ y : Y, (q ⁻¹' {y}).Countable)
    (countableMeet : ∀ (n : ℕ) (s : ℕ → Set Y),
      (∀ k, s k ∈ W n) → (⋂ k, s k) ∈ W n)
    (good : ∀ n : ℕ, (Fin n → X) → Prop)
    (hchildren : ∀ n (a : Fin n → X), good n a →
      q '' {b : X | good (n+1) (Fin.snoc a b)} ∈ W n)
    (n : ℕ) :
    everyGoodRepExtends q good n ∈ initialUltrafilter W (n+1) := by
  classical
  change everyGoodRepExtends q good n ∈ Filter.bind
    (initialUltrafilter W n : Filter (Fin n → Y))
      (fun e => ↑((W n).map (fun y => Fin.snoc e y) : Ultrafilter (Fin (n+1) → Y)))
  rw [Filter.mem_bind']
  apply mem_of_superset Filter.univ_mem
  intro e _
  change everyGoodRepExtends q good n ∈ (W n).map (fun y => Fin.snoc e y)
  rw [Ultrafilter.mem_map]
  let P : Set (Fin n → X) :=
    {a | good n a ∧ ∀ i : Fin n, q (a i) = e i}
  have countP : P.Countable :=
    (Set.countable_pi (s := fun i : Fin n => q ⁻¹' {e i})
      (fun i => hcount (e i))).mono (fun _ ha => ha.2)
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp⟩ := countP.exists_surjective hP
    let children (k : ℕ) := q '' {b | good (n+1) (Fin.snoc (p k).1 b)}
    have hm (k : ℕ) : children k ∈ W n :=
      hchildren n (p k).1 (p k).2.1
    apply mem_of_superset (countableMeet n children hm)
    intro y hy
    change Fin.snoc e y ∈ everyGoodRepExtends q good n
    intro a ag ae
    have ae' (i : Fin n) : q (a i) = e i := by
      simpa only [Fin.snoc_castSucc] using ae i
    obtain ⟨k,hk⟩ := hp ⟨a,ag,ae'⟩
    have hk' : (p k).1 = a := congrArg Subtype.val hk
    obtain ⟨b,bg,be⟩ := Set.mem_iInter.mp hy k
    exact ⟨b, by simpa only [Fin.snoc_last] using be, hk' ▸ bg⟩
  · apply mem_of_superset Filter.univ_mem
    intro y _
    change Fin.snoc e y ∈ everyGoodRepExtends q good n
    intro a ag ae
    exact False.elim (hP ⟨a,ag,fun i => by simpa only [Fin.snoc_castSucc] using ae i⟩)

#print axioms everyGoodRepExtends_full

end

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Filter Function

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

def readInitial {Y : Type*} (n : ℕ) (d : ℕ → Y) : Fin n → Y :=
  fun i => d i

theorem compactWitness_yields_full_finite_tests
    {X Y : Type*} [TopologicalSpace X]
    (q : X → Y) (W : ℕ → Ultrafilter Y)
    (hcount : ∀ y : Y, (q ⁻¹' {y}).Countable)
    (countableMeet : ∀ (n : ℕ) (s : ℕ → Set Y),
      (∀ k, s k ∈ W n) → (⋂ k, s k) ∈ W n)
    (A : Set (ℕ → Y)) (K : Set (ℕ → X)) (hK : IsClosed K)
    (sub : K ⊆ (fun w => q ∘ w) ⁻¹' A)
    (good : ∀ n : ℕ, (Fin n → X) → Prop)
    (empty_good : good 0 Fin.elim0)
    (realizes : ∀ n (a : Fin n → X), good n a →
      ∃ w ∈ K, ∀ i : Fin n, w i = a i)
    (hchildren : ∀ n (a : Fin n → X), good n a →
      q '' {b : X | good (n+1) (Fin.snoc a b)} ∈ W n) :
    ∃ T : ∀ n, Set (Fin (n+1) → Y),
      (∀ n, T n ∈ initialUltrafilter W (n+1)) ∧
      ⋂ n, readInitial (n+1) ⁻¹' T n ⊆ A := by
  refine ⟨everyGoodRepExtends q good, everyGoodRepExtends_full q W hcount
    countableMeet good hchildren, ?_⟩
  intro d hd
  have hext n : readInitial (n+1) d ∈ everyGoodRepExtends q good n :=
    Set.mem_iInter.mp hd n
  obtain ⟨w, hw, hqw⟩ := closed_representative_of_good_extensions q K hK d
    good empty_good realizes (fun n a ha hqa => hext n a ha hqa)
  have h : q ∘ w = d := funext hqw
  have hm : q ∘ w ∈ A := sub hw
  simpa only [h] using hm

#print axioms compactWitness_yields_full_finite_tests

theorem full_finite_tests_forces_ultrafilter
    {Y : Type*} (F : Filter (ℕ → Y)) [F.NeBot] [CountableInterFilter F]
    (W : ℕ → Ultrafilter Y)
    (marg : ∀ n, F.map (readInitial n) = initialUltrafilter W n)
    (positive : ∀ A : Set (ℕ → Y), Aᶜ ∉ F →
      ∃ T : ∀ n, Set (Fin (n+1) → Y),
        (∀ n, T n ∈ initialUltrafilter W (n+1)) ∧
        ⋂ n, readInitial (n+1) ⁻¹' T n ⊆ A)
    : ∃ U : Ultrafilter (ℕ → Y), (U : Filter (ℕ → Y)) = F ∧
      ∀ n, U.map (readInitial n) = initialUltrafilter W n := by
  have hc (A : Set (ℕ → Y)) : Aᶜ ∉ F ↔ A ∈ F := by
    refine ⟨?_, Filter.compl_notMem⟩
    intro h
    obtain ⟨T, hT, sub⟩ := positive A h
    apply mem_of_superset (countable_iInter_mem.mpr ?_) sub
    intro n
    change T n ∈ F.map (readInitial (n+1))
    rw [marg (n+1)]
    exact hT n
  let U := Ultrafilter.ofComplNotMemIff F hc
  have hU n : U.map (readInitial n) = initialUltrafilter W n :=
    Ultrafilter.coe_injective (marg n)
  exact ⟨U, rfl, hU⟩

theorem candidate_with_same_finite_marginals_unique
    {Y : Type*} (U V : Ultrafilter (ℕ → Y))
    (W : ℕ → Ultrafilter Y)
    (Vc : ∀ S : ℕ → Set (ℕ → Y), (∀ n, S n ∈ V) → (⋂ n, S n) ∈ V)
    (Vmarg : ∀ n, V.map (readInitial n) = initialUltrafilter W n)
    (positive : ∀ A : Set (ℕ → Y), A ∈ U →
      ∃ T : ∀ n, Set (Fin (n+1) → Y),
        (∀ n, T n ∈ initialUltrafilter W (n+1)) ∧
        ⋂ n, readInitial (n+1) ⁻¹' T n ⊆ A) :
    V = U := by
  apply Ultrafilter.eq_of_le
  intro A hA
  obtain ⟨T, hT, sub⟩ := positive A hA
  apply mem_of_superset (Vc (fun n => readInitial (n+1) ⁻¹' T n) ?_) sub
  intro n
  change T n ∈ V.map (readInitial (n+1))
  rw [Vmarg (n+1)]
  exact hT n

#print axioms full_finite_tests_forces_ultrafilter
#print axioms candidate_with_same_finite_marginals_unique

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Function MeasureTheory MeasurableSpace
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
  (RawTapeDeterminacy rawTapeDet_nullMeasurable)

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

theorem all_events_completed_of_tape_determinacy
    {X : Type*} [MeasurableSpace X] [CountablySeparated X] [Nonempty X]
    (ad : RawTapeDeterminacy) (m : Measure X) [IsFiniteMeasure m] (A : Set X) :
    NullMeasurableSet A m := by
  classical
  obtain ⟨f, mf, hf⟩ := measurable_injection_nat_bool_of_countablySeparated (α := X)
  let g : Tape → X := invFun f
  have g_left : LeftInverse g f := leftInverse_invFun hf
  have pres : MeasurePreserving f m (m.map f) := ⟨mf,rfl⟩
  have h : NullMeasurableSet (g ⁻¹' A) (m.map f) :=
    rawTapeDet_nullMeasurable ad (m.map f) _
  have z := h.preimage pres.quasiMeasurePreserving
  change NullMeasurableSet ((g ∘ f) ⁻¹' A) m at z
  rwa [show g ∘ f = id from funext g_left, preimage_id] at z

#print axioms all_events_completed_of_tape_determinacy

theorem completed_raw_fubini_iff
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [CountablySeparated (X × Y)] [Nonempty (X × Y)]
    (ad : RawTapeDeterminacy) (m : Measure X) (n : Measure Y)
    [IsFiniteMeasure m] [IsFiniteMeasure n] (A : Set (X × Y)) :
    (∀ᵐ z ∂m.prod n, z ∈ A) ↔ ∀ᵐ x ∂m, ∀ᵐ y ∂n, (x,y) ∈ A := by
  refine ⟨Measure.ae_ae_of_ae_prod, ?_⟩
  intro h
  obtain ⟨B, _, hm, he⟩ := (all_events_completed_of_tape_determinacy ad (m.prod n) A).exists_measurable_subset_ae_eq
  have rawEq := Measure.ae_ae_of_ae_prod he
  have h' : ∀ᵐ x ∂m, ∀ᵐ y ∂n, (x,y) ∈ B := by
    filter_upwards [rawEq,h] with x ex ax
    filter_upwards [ex,ax] with y ey hy
    exact ey.mpr hy
  have p := (Measure.ae_prod_mem_iff_ae_ae_mem hm).mpr h'
  filter_upwards [p,he] with z hz ez
  exact ez.mp hz

#print axioms completed_raw_fubini_iff


theorem ae_mem_exact_of_completed_measurePreserving
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} {f : X → Y}
    (h : MeasurePreserving f m n)
    {A : Set Y} (hA : NullMeasurableSet A n) : f ⁻¹' A ∈ ae m ↔ A ∈ ae n := by
  have hc : NullMeasurableSet Aᶜ (m.map f) := h.map_eq.symm ▸ hA.compl
  change m (f ⁻¹' A)ᶜ = 0 ↔ n Aᶜ = 0
  rw [← preimage_compl, ← Measure.map_apply₀ h.measurable.aemeasurable hc, h.map_eq]

#print axioms ae_mem_exact_of_completed_measurePreserving

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery




open Set Filter Function MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

def recoveryAttachRows {X : Type*} (n : ℕ) (a : Fin n → X) (t : ℕ → X) (i : ℕ) : X :=
  if hi : i < n then a ⟨i,hi⟩ else t (i-n)

def recoveryRowCons {X : Type*} (x : X) (t : ℕ → X) : ℕ → X
  | 0 => x
  | k+1 => t k

#print axioms recoveryRowCons

theorem recoveryAttachRows_zero {X : Type*} (a : Fin 0 → X) (t : ℕ → X) :
    recoveryAttachRows 0 a t = t := by
  funext i
  simp only [recoveryAttachRows, Nat.not_lt_zero, dite_false, Nat.sub_zero]

theorem recoveryAttachRows_read {X : Type*} {n : ℕ} (a : Fin n → X)
    (t : ℕ → X) (i : Fin n) : recoveryAttachRows n a t i = a i := by
  exact dite_eq_left i.isLt

theorem recoveryAttachRows_snoc {X : Type*} {n : ℕ} (a : Fin n → X)
    (x : X) (t : ℕ → X) :
    recoveryAttachRows (n+1) (Fin.snoc a x) t =
      recoveryAttachRows n a (recoveryRowCons x t) := by
  funext i
  by_cases hi : i < n
  · have hi' : i < n+1 := by omega
    simp only [recoveryAttachRows, dite_eq_left hi, dite_eq_left hi']
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => X) x a ⟨i,hi⟩
  · by_cases he : i = n
    · subst i
      rw [recoveryAttachRows, recoveryAttachRows]
      rw [dite_eq_left (Nat.lt_succ_self n), dite_eq_right (Nat.lt_irrefl n), Nat.sub_self]
      exact Fin.snoc_last (α := fun _ : Fin (n+1) => X) x a
    · have hl : ¬ i < n+1 := by omega
      have eq : i-n = (i-(n+1))+1 := by omega
      simp only [recoveryAttachRows, dite_eq_right hi, dite_eq_right hl, eq, recoveryRowCons]

theorem recoveryAttachRows_continuous {X : Type*} [TopologicalSpace X]
    (n : ℕ) (a : Fin n → X) :
    Continuous (recoveryAttachRows n a : (ℕ → X) → (ℕ → X)) := by
  apply continuous_pi
  intro i
  by_cases hi : i < n
  · simpa only [recoveryAttachRows, dite_eq_left hi] using
      (continuous_const : Continuous fun _ : ℕ → X => a ⟨i,hi⟩)
  · simpa only [recoveryAttachRows, dite_eq_right hi] using
      (continuous_apply (i-n) : Continuous fun t : ℕ → X => t (i-n))

theorem compact_positive_prefix_extension
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace (ℕ → X)]
    (q : X → Y) (m : ℕ → Measure X) [∀ i, IsProbabilityMeasure (m i)]
    (P : ℕ → Measure (ℕ → X)) [∀ n, IsProbabilityMeasure (P n)]
    (W : ℕ → Ultrafilter Y)
    (hrep : ∀ i (A : Set Y), q ⁻¹' A ∈ ae (m i) ↔ A ∈ W i)
    (split : ∀ n, MeasurePreserving
      (fun z : X × (ℕ → X) => recoveryRowCons z.1 z.2)
      ((m n).prod (P (n+1))) (P n))
    (K : Set (ℕ → X)) (hK : IsClosed K) (hpos : 0 < P 0 K) :
    ∃ good : ∀ n : ℕ, (Fin n → X) → Prop,
      good 0 Fin.elim0 ∧
      (∀ n (a : Fin n → X), good n a →
        ∃ w ∈ K, ∀ i : Fin n, w i = a i) ∧
      ∀ n (a : Fin n → X), good n a →
        q '' {b : X | good (n+1) (Fin.snoc a b)} ∈ W n := by
  classical
  let sectionSet n a := recoveryAttachRows n a ⁻¹' K
  let good n a := 0 < P n (sectionSet n a)
  have ms n a : MeasurableSet (sectionSet n a) :=
    (hK.preimage (recoveryAttachRows_continuous n a)).measurableSet
  refine ⟨good, ?_, ?_, ?_⟩
  · change 0 < P 0 (recoveryAttachRows 0 Fin.elim0 ⁻¹' K)
    have e : recoveryAttachRows 0 (Fin.elim0 : Fin 0 → X) = id :=
      funext (recoveryAttachRows_zero _)
    rwa [e, preimage_id]
  · intro n a ha
    have hn : (sectionSet n a).Nonempty := Set.nonempty_iff_ne_empty.mpr
      (fun he => ha.ne' (show P n (sectionSet n a) = 0 by rw [he,measure_empty]))
    obtain ⟨t,ht⟩ := hn
    exact ⟨recoveryAttachRows n a t,ht,recoveryAttachRows_read a t⟩
  · intro n a ha
    let E : Set Y := q '' {b : X | good (n+1) (Fin.snoc a b)}
    change E ∈ W n
    by_contra hb
    have hc : q ⁻¹' Eᶜ ∈ ae (m n) :=
      (hrep n Eᶜ).mpr (Ultrafilter.compl_mem_iff_notMem.mpr hb)
    let B := (fun z : X × (ℕ → X) => recoveryRowCons z.1 z.2) ⁻¹' sectionSet n a
    have mb : MeasurableSet B := (split n).measurable (ms n a)
    have eb (x : X) : (fun t : ℕ → X => (x,t)) ⁻¹' B = sectionSet (n+1) (Fin.snoc a x) := by
      ext t
      change recoveryAttachRows n a (recoveryRowCons x t) ∈ K ↔
        recoveryAttachRows (n+1) (Fin.snoc a x) t ∈ K
      rw [recoveryAttachRows_snoc]
    have hc' : ∀ᵐ x ∂m n, x ∈ q ⁻¹' Eᶜ := hc
    have hzero : ∀ᵐ x ∂m n, P (n+1)
        ((fun t : ℕ → X => (x,t)) ⁻¹' B) = 0 := by
      filter_upwards [hc'] with x hx
      rw [eb]
      by_contra hz
      have hg : good (n+1) (Fin.snoc a x) := pos_iff_ne_zero.mpr hz
      exact hx ⟨x,hg,rfl⟩
    have eqprod : P n (sectionSet n a) =
        ((m n).prod (P (n+1))) B := by
      rw [← (split n).map_eq, Measure.map_apply (split n).measurable (ms n a)]
    have hmass : P n (sectionSet n a) = 0 := by
      rw [eqprod, Measure.prod_apply mb, lintegral_congr_ae hzero, lintegral_zero]
    exact ha.ne' hmass

#print axioms recoveryAttachRows_snoc
#print axioms compact_positive_prefix_extension

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Filter MeasureTheory Function
open scoped ENNReal

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

variable {X Y : Type*} [MeasurableSpace X]

private def recoveryLastRowsEquiv (n : ℕ) : ((Fin n → X) × X) ≃ᵐ (Fin (n+1) → X) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (Fin.last n)).symm

private theorem recoveryLastRowsEquiv_apply (n : ℕ) (p : (Fin n → X) × X) :
    recoveryLastRowsEquiv n p = Fin.snoc p.1 p.2 := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => X) (Fin.last n) p.2 p.1 =
    Fin.snoc p.1 p.2
  exact Fin.insertNth_last' p.2 p.1

private theorem recoveryLastRows_map (m : ℕ → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] (n : ℕ) :
    ((Measure.pi fun i : Fin n => m i).prod (m n)).map (recoveryLastRowsEquiv n) =
      Measure.pi fun i : Fin (n+1) => m i := by
  let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (Fin.last n))
  have hh : MeasurePreserving f (Measure.pi fun i : Fin (n+1) => m i)
      ((m n).prod (Measure.pi fun i : Fin n => m i)) := by
    simpa only [f,Fin.val_last,Fin.succAbove_last_apply,Fin.val_castSucc] using
      (measurePreserving_piFinSuccAbove (fun i : Fin (n+1) => m i) (Fin.last n))
  exact ((MeasurePreserving.symm f hh).comp Measure.measurePreserving_swap).map_eq

theorem finiteRawProduct_represents_ordered_ultrafilter
    [Nonempty X]
    [∀ n : ℕ, MeasurableSpace.CountablySeparated ((Fin n → X) × X)]
    (ad : InvariantsUniversality.Chapter8.MissingMass.RawTapeDeterminacy)
    (q : X → Y) (m : ℕ → Measure X) [∀ i, IsProbabilityMeasure (m i)]
    (W : ℕ → Ultrafilter Y)
    (hrep : ∀ i (A : Set Y), q ⁻¹' A ∈ ae (m i) ↔ A ∈ W i) :
    ∀ n (A : Set (Fin n → Y)), (fun r : Fin n → X => q ∘ r) ⁻¹' A ∈
      ae (Measure.pi fun i : Fin n => m i) ↔ A ∈ initialUltrafilter W n := by
  intro n
  induction n with
  | zero =>
    intro A
    change _ ↔ A ∈ (pure Fin.elim0 : Ultrafilter (Fin 0 → Y))
    rw [Ultrafilter.mem_pure]
    have e (r : Fin 0 → X) : q ∘ r = Fin.elim0 := funext fun i => Fin.elim0 i
    constructor
    · intro h
      obtain ⟨r,hr⟩ := Filter.nonempty_of_mem h
      have hr' : q ∘ r ∈ A := hr
      exact e r ▸ hr'
    · intro h
      refine Eventually.of_forall fun r => ?_
      change q ∘ r ∈ A
      rw [e r]
      exact h
  | succ n ih =>
    intro A
    let m0 : Measure (Fin n → X) := Measure.pi (fun i : Fin n => m i)
    let P : Set ((Fin n → X) × X) :=
      {z | Fin.snoc (q ∘ z.1) (q z.2) ∈ A}
    let Q : Set (Fin (n+1) → X) := (fun r : Fin (n+1) → X => q ∘ r) ⁻¹' A
    have eP : recoveryLastRowsEquiv n ⁻¹' Q = P := by
      ext z
      change q ∘ recoveryLastRowsEquiv n z ∈ A ↔ Fin.snoc (q ∘ z.1) (q z.2) ∈ A
      rw [recoveryLastRowsEquiv_apply, Fin.comp_snoc]
    have hae := (recoveryLastRowsEquiv (X := X) n).map_ae
      ((Measure.pi fun i : Fin n => m i).prod (m n))
    rw [recoveryLastRows_map m n] at hae
    change Q ∈ ae (Measure.pi fun i : Fin (n+1) => m i) ↔ _
    rw [← hae, Filter.mem_map, eP]
    let _ : IsFiniteMeasure m0 := inferInstanceAs (IsFiniteMeasure (Measure.pi fun i : Fin n => m i))
    change (∀ᵐ z ∂m0.prod (m n), z ∈ P) ↔ _
    rw [completed_raw_fubini_iff ad m0 (m n) P]
    let E : Set (Fin n → Y) :=
      {d | A ∈ (W n).map (fun y => Fin.snoc d y)}
    have hE : {a : Fin n → X | ∀ᵐ x ∂m n, (a,x) ∈ P} =
        (fun r : Fin n → X => q ∘ r) ⁻¹' E := by
      ext r
      exact hrep n ((fun y => Fin.snoc (q ∘ r) y) ⁻¹' A)
    change {a : Fin n → X | ∀ᵐ x ∂m n, (a,x) ∈ P} ∈ ae m0 ↔ _
    rw [hE, ih E]
    change E ∈ initialUltrafilter W n ↔ A ∈ Filter.bind
      (initialUltrafilter W n : Filter (Fin n → Y))
      (fun d => ↑((W n).map (fun y => Fin.snoc d y) : Ultrafilter (Fin (n+1) → Y)))
    exact Iff.rfl

#print axioms finiteRawProduct_represents_ordered_ultrafilter

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery



open Set Function Finset MeasureTheory MeasurableSpace
open scoped ENNReal BigOperators

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

noncomputable section

abbrev RecoveryBinaryRow := ℕ → Bool
abbrev RecoveryBinaryRows := ℕ → RecoveryBinaryRow

private theorem rowBitClopen {I : Type*} (i : I) (j : ℕ) :
    IsClopen ((fun r : I → RecoveryBinaryRow => r i j) ⁻¹' {true}) :=
  (isClopen_discrete {true}).preimage ((continuous_apply j).comp (continuous_apply i))

private theorem boundedBitGenerators_generate
    {I : Type*} [OpensMeasurableSpace (I → RecoveryBinaryRow)]
    (C : Set (Set (I → RecoveryBinaryRow)))
    (hC : ∀ S ∈ C, IsClopen S)
    (hc : ∀ i j, (fun r : I → RecoveryBinaryRow => r i j) ⁻¹' {true} ∈ C) :
    (inferInstance : MeasurableSpace (I → RecoveryBinaryRow)) =
      MeasurableSpace.generateFrom C := by
  refine le_antisymm ?_
    (MeasurableSpace.generateFrom_le fun S hS => (hC S hS).isOpen.measurableSet)
  have read (i : I) : @Measurable (I → RecoveryBinaryRow) RecoveryBinaryRow
      (MeasurableSpace.generateFrom C) inferInstance (fun r => r i) := by
    let _ : MeasurableSpace (I → RecoveryBinaryRow) := MeasurableSpace.generateFrom C
    change Measurable (fun r : I → RecoveryBinaryRow => r i)
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_to_bool (MeasurableSpace.measurableSet_generateFrom (hc i j))
  change (⨆ i : I, (inferInstance : MeasurableSpace RecoveryBinaryRow).comap
    (fun r : I → RecoveryBinaryRow => r i)) ≤ MeasurableSpace.generateFrom C
  exact iSup_le fun i => measurable_iff_comap_le.mp (read i)

private def rawClopenCylinderFamily : Set (Set RecoveryBinaryRows) :=
  {S | IsClopen S ∧ S ∈ measurableCylinders (fun _ : ℕ => RecoveryBinaryRow)}

private theorem rawClopenCylinderFamily_gen :
    (inferInstance : MeasurableSpace RecoveryBinaryRows) =
      MeasurableSpace.generateFrom rawClopenCylinderFamily := by
  apply boundedBitGenerators_generate _ (fun _ h => h.1)
  intro i j
  refine ⟨rowBitClopen i j, ?_⟩
  let J : Finset ℕ := {i}
  let k : J := ⟨i,Finset.mem_singleton_self i⟩
  let V : Set (J → RecoveryBinaryRow) := (fun t => t k j) ⁻¹' {true}
  exact (mem_measurableCylinders _).mpr
    ⟨J,V,(rowBitClopen k j).isOpen.measurableSet,rfl⟩

private theorem rawClopenCylinderFamily_ring : IsSetRing rawClopenCylinderFamily := by
  apply IsSetAlgebra.isSetRing
  refine ⟨⟨isClopen_empty,empty_mem_measurableCylinders _⟩,?_,?_⟩
  · intro _ h
    exact ⟨h.1.compl,compl_mem_measurableCylinders h.2⟩
  · intro _ _ hs ht
    exact ⟨hs.1.union ht.1,union_mem_measurableCylinders hs.2 ht.2⟩

private theorem rawFiniteProducts_projective (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] :
    IsProjectiveMeasureFamily (α := fun _ : ℕ => RecoveryBinaryRow)
      (fun I : Finset ℕ => (Measure.pi (fun i : I => m i))) := by
  refine fun I J hJI => Measure.pi_eq (fun s ms => ?_)
  classical
  simp_rw [Measure.map_apply
      (Finset.measurable_restrict₂ (X := fun _ : ℕ => RecoveryBinaryRow) hJI)
      (MeasurableSet.univ_pi ms), Finset.restrict₂_preimage hJI,
    Measure.pi_pi, prod_eq_prod_extend]
  refine (prod_subset_one_on_sdiff hJI (fun x hx => ?_) (fun x hx => ?_)).symm
  · rw [Function.extend_val_apply (mem_sdiff.1 hx).1, dite_eq_right (mem_sdiff.1 hx).2,
      measure_univ]
  · rw [Function.extend_val_apply hx, Function.extend_val_apply (hJI hx), dite_eq_left hx]

private def rawClopenProductContent (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] :
    AddContent ℝ≥0∞ rawClopenCylinderFamily where
  toFun := projectiveFamilyContent (rawFiniteProducts_projective m)
  empty' := addContent_empty
  sUnion' I hI hd hm :=
    (projectiveFamilyContent (rawFiniteProducts_projective m)).sUnion' I
      (fun _ hS => (hI hS).2) hd hm.2

private theorem rawClopenProductContent_sigma (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] : (rawClopenProductContent m).IsSigmaSubadditive := by
  intro f hf hfU
  obtain ⟨K,hK⟩ := hfU.1.isClosed.isCompact.elim_finite_subcover f
    (fun i => (hf i).1.isOpen) Set.Subset.rfl
  have hm : (⋃ i ∈ K, f i) ∈ rawClopenCylinderFamily :=
    rawClopenCylinderFamily_ring.biUnion_mem K (fun i _ => hf i)
  calc rawClopenProductContent m (⋃ i, f i)
    _ ≤ rawClopenProductContent m (⋃ i ∈ K, f i) :=
      addContent_mono rawClopenCylinderFamily_ring.isSetSemiring hfU hm hK
    _ ≤ ∑ i ∈ K, rawClopenProductContent m (f i) :=
      addContent_biUnion_le rawClopenCylinderFamily_ring (fun i _ => hf i)
    _ ≤ ∑' i, rawClopenProductContent m (f i) := ENNReal.sum_le_tsum _

def rawClopenProduct (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] : Measure RecoveryBinaryRows :=
  (rawClopenProductContent m).measure rawClopenCylinderFamily_ring.isSetSemiring
    rawClopenCylinderFamily_gen.le (rawClopenProductContent_sigma m)

private theorem rawClopenProduct_clopenMarginal (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (I : Finset ℕ) {S : Set (I → RecoveryBinaryRow)}
    (hS : IsClopen S) :
    rawClopenProduct m (cylinder I S) = Measure.pi (fun i : I => m i) S := by
  have hc : cylinder I S ∈ rawClopenCylinderFamily := by
    have hcont : Continuous (I.restrict : RecoveryBinaryRows → (I → RecoveryBinaryRow)) :=
      continuous_pi (fun i => continuous_apply (i : ℕ))
    exact ⟨hS.preimage hcont,
      (mem_measurableCylinders _).mpr ⟨I,S,hS.isOpen.measurableSet,rfl⟩⟩
  rw [rawClopenProduct, AddContent.measure_eq _ _ rawClopenCylinderFamily_gen _ hc]
  exact projectiveFamilyContent_cylinder (rawFiniteProducts_projective m) hS.isOpen.measurableSet

theorem rawClopenProduct_isProbability (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] : IsProbabilityMeasure (rawClopenProduct m) := by
  constructor
  rw [← cylinder_univ (∅ : Finset ℕ), rawClopenProduct_clopenMarginal m _
    isClopen_univ, measure_univ]

theorem rawClopenProduct_projective (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] :
    IsProjectiveLimit (rawClopenProduct m) (fun I : Finset ℕ => Measure.pi (fun i : I => m i)) := by
  intro I
  have mg : Measurable (I.restrict : RecoveryBinaryRows → (I → RecoveryBinaryRow)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i : ℕ))
  let _ : IsProbabilityMeasure (rawClopenProduct m) := rawClopenProduct_isProbability m
  let _ : IsProbabilityMeasure ((rawClopenProduct m).map I.restrict) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  let C : Set (Set (I → RecoveryBinaryRow)) := {S | IsClopen S}
  have hgen : (inferInstance : MeasurableSpace (I → RecoveryBinaryRow)) =
      MeasurableSpace.generateFrom C :=
    boundedBitGenerators_generate C (fun _ h => h) (fun i j => rowBitClopen i j)
  have hPi : IsPiSystem C := fun _ hs _ ht _ => (show IsClopen _ from hs).inter ht
  refine ext_of_generate_finite C hgen hPi ?_ (by simp)
  intro S hS
  have hSc : IsClopen S := hS
  rw [Measure.map_apply mg hSc.isOpen.measurableSet]
  exact rawClopenProduct_clopenMarginal m I hSc

theorem rawClopenProduct_unique (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (P : Measure RecoveryBinaryRows)
    (hP : IsProjectiveLimit P (fun I : Finset ℕ => Measure.pi (fun i : I => m i))) :
    P = rawClopenProduct m :=
  hP.unique (rawClopenProduct_projective m)

#print axioms rawClopenProduct_projective
#print axioms rawClopenProduct_unique

end

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Filter Function MeasureTheory

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

theorem physicalProbabilityLaw_eq_of_all_initial_marginals
    {X : Type*} [MeasurableSpace X] (μ ν : Measure (ℕ → X))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n, μ.map (fun (r : ℕ → X) (i : Fin n) => r i) =
      ν.map (fun (r : ℕ → X) (i : Fin n) => r i)) :
    μ = ν := by
  classical
  let P (I : Finset ℕ) : Measure (I → X) := μ.map I.restrict
  have limitμ : IsProjectiveLimit μ P := fun _ => rfl
  have limitν : IsProjectiveLimit ν P := by
    intro I
    let n := I.sup id + 1
    let ii (i : I) : Fin n := ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    let f (a : Fin n → X) (i : I) := a (ii i)
    let g (r : ℕ → X) (i : Fin n) := r i
    have mf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_apply (ii i)
    have mg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    have e : (I.restrict : (ℕ → X) → (I → X)) = f ∘ g := rfl
    change ν.map I.restrict = μ.map I.restrict
    rw [e, ← Measure.map_map mf mg, ← Measure.map_map mf mg, h n]
  let _ : ∀ I, IsFiniteMeasure (P I) := fun I => inferInstanceAs
    (IsFiniteMeasure (μ.map I.restrict))
  exact limitμ.unique limitν

#print axioms physicalProbabilityLaw_eq_of_all_initial_marginals

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Function Filter MeasureTheory

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

noncomputable section

private def rawRangeInitialEquiv (n : ℕ) : ((Finset.range n : Finset ℕ) : Type) ≃ Fin n where
  toFun i := ⟨i,Finset.mem_range.mp i.property⟩
  invFun j := ⟨j,Finset.mem_range.mpr j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rawClopenProduct_prefixMap (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (n : ℕ) :
    MeasurePreserving (fun (r : RecoveryBinaryRows) (i : Fin n) => r i)
      (rawClopenProduct m) (Measure.pi (fun i : Fin n => m i)) := by
  let I := Finset.range n
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => RecoveryBinaryRow)
    (rawRangeInitialEquiv n)
  have hr : MeasurePreserving (I.restrict : RecoveryBinaryRows → (I → RecoveryBinaryRow))
      (rawClopenProduct m) (Measure.pi (fun i : I => m i)) :=
    ⟨measurable_pi_iff.mpr (fun i : I => measurable_pi_apply (i : ℕ)),
      rawClopenProduct_projective m I⟩
  have he : MeasurePreserving e (Measure.pi fun i : I => m i)
      (Measure.pi fun i : Fin n => m i) :=
    ⟨e.measurable, Measure.pi_map_piCongrLeft (rawRangeInitialEquiv n) (fun i : Fin n => m i)⟩
  exact he.comp hr

def rawClopenTailLaw (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (n : ℕ) : Measure RecoveryBinaryRows :=
  rawClopenProduct (fun i : ℕ => m (n+i))

theorem rawClopenTailLaw_prob (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (n : ℕ) : IsProbabilityMeasure (rawClopenTailLaw m n) :=
  rawClopenProduct_isProbability (fun i : ℕ => m (n+i))

theorem rawClopenTailLaw_prefix (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (n k : ℕ) :
    MeasurePreserving (fun (r : RecoveryBinaryRows) (i : Fin k) => r i)
      (rawClopenTailLaw m n) (Measure.pi (fun i : Fin k => m (n+i))) :=
  rawClopenProduct_prefixMap (fun i : ℕ => m (n+i)) k

private def rawClopenFinConsEquiv (k : ℕ) :
    (RecoveryBinaryRow × (Fin k → RecoveryBinaryRow)) ≃ᵐ (Fin (k+1) → RecoveryBinaryRow) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => RecoveryBinaryRow) 0).symm

private theorem rawClopenFinConsEquiv_apply (k : ℕ) (a : RecoveryBinaryRow)
    (t : Fin k → RecoveryBinaryRow) : rawClopenFinConsEquiv k (a,t) = Fin.cons a t := by
  change Fin.insertNth (α := fun _ : Fin (k+1) => RecoveryBinaryRow) 0 a t = Fin.cons a t
  exact Fin.insertNth_zero' a t

theorem rawClopenTailLaw_split (m : ℕ → Measure RecoveryBinaryRow)
    [∀ i, IsProbabilityMeasure (m i)] (n : ℕ) :
    MeasurePreserving (fun z : RecoveryBinaryRow × RecoveryBinaryRows => recoveryRowCons z.1 z.2)
      ((m n).prod (rawClopenTailLaw m (n+1))) (rawClopenTailLaw m n) := by
  let c (z : RecoveryBinaryRow × RecoveryBinaryRows) := recoveryRowCons z.1 z.2
  let Q := ((m n).prod (rawClopenTailLaw m (n+1))).map c
  let _ : ∀ j, IsProbabilityMeasure (rawClopenTailLaw m j) := rawClopenTailLaw_prob m
  have mc : Measurable c := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).mpr inferInstance
  refine ⟨mc, ?_⟩
  change Q = rawClopenTailLaw m n
  apply physicalProbabilityLaw_eq_of_all_initial_marginals
  intro k
  let g (r : RecoveryBinaryRows) (i : Fin k) := r i
  have hg := (rawClopenTailLaw_prefix m n k).map_eq
  change Q.map g = _
  rw [hg]
  cases k with
  | zero =>
    have e : g = (fun _ => (Fin.elim0 : Fin 0 → RecoveryBinaryRow)) :=
      funext fun _ => funext fun i => Fin.elim0 i
    rw [e, Measure.map_const, measure_univ, one_smul,
      Measure.pi_of_empty (fun i : Fin 0 => m (n+i)) (Fin.elim0 : Fin 0 → RecoveryBinaryRow)]
  | succ k =>
    have mg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => RecoveryBinaryRow) 0)
    have hfin : MeasurePreserving E (Measure.pi fun i : Fin (k+1) => m (n+i))
        ((m n).prod (Measure.pi fun i : Fin k => m ((n+1)+i))) := by
      simpa only [E, Fin.val_zero, Nat.add_zero, Fin.succAbove_zero, Fin.val_succ,
        Nat.add_succ, Nat.succ_add] using
        (measurePreserving_piFinSuccAbove (fun i : Fin (k+1) => m (n+i)) 0)
    have hcons : MeasurePreserving (rawClopenFinConsEquiv k)
        ((m n).prod (Measure.pi fun i : Fin k => m ((n+1)+i)))
        (Measure.pi fun i : Fin (k+1) => m (n+i)) := MeasurePreserving.symm E hfin
    let J : RecoveryBinaryRow × RecoveryBinaryRows → RecoveryBinaryRow × (Fin k → RecoveryBinaryRow) :=
      Prod.map id (fun (r : RecoveryBinaryRows) (i : Fin k) => r i)
    have hJ : MeasurePreserving J ((m n).prod (rawClopenTailLaw m (n+1)))
        ((m n).prod (Measure.pi fun i : Fin k => m ((n+1)+i))) :=
      (MeasurePreserving.id (m n)).prod (rawClopenTailLaw_prefix m (n+1) k)
    have e : g ∘ c = rawClopenFinConsEquiv k ∘ J := by
      funext z i
      rw [Function.comp_apply, Function.comp_apply, rawClopenFinConsEquiv_apply]
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    change (((m n).prod (rawClopenTailLaw m (n+1))).map c).map g = _
    rw [Measure.map_map mg mc, e, ← Measure.map_map hcons.measurable hJ.measurable,
      hJ.map_eq,hcons.map_eq]

#print axioms rawClopenProduct_prefixMap
#print axioms rawClopenTailLaw_split

end

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery


open Set Filter MeasureTheory Function
open scoped ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (ultrafilter_countable_meets)

namespace InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery

private theorem actualDegree_fibres_countable_for_recovery (d : ActualDegrees) :
    (actualDegree ⁻¹' {d}).Countable := by
  obtain ⟨p,rfl⟩ := actualDegree_surjective d
  let lift (x : Tape) (i : ℕ) := Part.some (tapeNat x i)
  have inj : Injective lift := by
    intro x y h
    funext i
    have eq := Part.some_injective (congrFun h i)
    cases hx : x i <;> cases hy : y i <;> simp_all [tapeNat]
  have count := native_single_total_oracle_recursive_functions_countable (lift p)
  apply (count.preimage inj).mono
  intro x hx
  exact (actualDegree_eq_iff x p).mp (Set.mem_singleton_iff.mp hx) |>.1

/-- Faithful replacement for the printed determination-by-finite-marginals lemma.
The raw product is the actual independent product of the arbitrary given Borel
probabilities (its exact finite projections and uniqueness are proved by
`rawClopenProduct_projective` and `rawClopenProduct_unique`), and the comparison
is on the actual native Turing degree quotient. -/
theorem printed_determination_by_finite_marginals_8_6_1
    (AD : FullHistoryNaturalAD)
    (m : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (m i)]
    (W : ℕ → Ultrafilter ActualDegrees)
    (induces : ∀ i (A : Set ActualDegrees), (m i) (actualDegree ⁻¹' A) = 1 ↔ A ∈ W i) :
    ∃ U : Ultrafilter (ℕ → ActualDegrees),
      (∀ A : Set (ℕ → ActualDegrees),
        rawClopenProduct m ((fun rows => actualDegree ∘ rows) ⁻¹' A) = 1 ↔ A ∈ U) ∧
      (∀ n, U.map (readInitial n) = initialUltrafilter W n) ∧
      ∀ V : Ultrafilter (ℕ → ActualDegrees),
        (∀ n, V.map (readInitial n) = initialUltrafilter W n) → V = U := by
  let ad := rawTapeDeterminacy_of_naturalAD (naturalAD_of_fullHistory AD)
  let μ := rawClopenProduct m
  let _ : IsProbabilityMeasure μ := rawClopenProduct_isProbability m
  let D (r : ℕ → Tape) : ℕ → ActualDegrees := actualDegree ∘ r
  let F := Filter.map D (ae μ)
  have rep i (A : Set ActualDegrees) : actualDegree ⁻¹' A ∈ ae (m i) ↔ A ∈ W i :=
    (mem_ae_iff_prob_eq_one₀ (rawTapeDet_nullMeasurable ad (m i) _)).trans (induces i A)
  have marg n : F.map (readInitial n) = initialUltrafilter W n := by
    ext A
    let f (r : ℕ → Tape) (i : Fin n) := r i
    let Q : Set (Fin n → Tape) := (fun r : Fin n → Tape => actualDegree ∘ r) ⁻¹' A
    let p : Measure (Fin n → Tape) := Measure.pi fun i : Fin n => m i
    have hf : MeasurePreserving f μ p := rawClopenProduct_prefixMap m n
    have nq := all_events_completed_of_tape_determinacy ad p Q
    have EA : f ⁻¹' Q ∈ ae μ ↔ Q ∈ ae p :=
      ae_mem_exact_of_completed_measurePreserving hf nq
    change f ⁻¹' Q ∈ ae μ ↔ A ∈ initialUltrafilter W n
    exact EA.trans (finiteRawProduct_represents_ordered_ultrafilter ad actualDegree m W rep n A)
  have pos : ∀ A : Set (ℕ → ActualDegrees), Aᶜ ∉ F →
      ∃ T : ∀ n, Set (Fin (n+1) → ActualDegrees),
        (∀ n, T n ∈ initialUltrafilter W (n+1)) ∧
        ⋂ n, readInitial (n+1) ⁻¹' T n ⊆ A := by
    intro A h
    let E := D ⁻¹' A
    have hp : 0 < μ E := pos_iff_ne_zero.mpr fun hz => h (by
      change D ⁻¹' Aᶜ ∈ ae μ
      rw [preimage_compl]
      exact compl_mem_ae_iff.mpr hz)
    have nm := all_events_completed_of_tape_determinacy ad μ E
    obtain ⟨E', sub, hm, he⟩ := nm.exists_measurable_subset_ae_eq
    have hE : 0 < μ E' := (measure_congr he).symm ▸ hp
    obtain ⟨K, hsub, hcomp, hpK⟩ := hm.exists_lt_isCompact hE
    have hp0 : 0 < rawClopenTailLaw m 0 K := by
      simpa only [rawClopenTailLaw, Nat.zero_add] using hpK
    let _ : ∀ n, IsProbabilityMeasure (rawClopenTailLaw m n) := rawClopenTailLaw_prob m
    obtain ⟨good, h0, realizes, hchild⟩ := compact_positive_prefix_extension
      actualDegree m (rawClopenTailLaw m) W rep (rawClopenTailLaw_split m) K hcomp.isClosed hp0
    exact compactWitness_yields_full_finite_tests actualDegree W
      actualDegree_fibres_countable_for_recovery
      (fun n => ultrafilter_countable_meets ad (W n)) A K hcomp.isClosed
      (hsub.trans sub) good h0 realizes hchild
  obtain ⟨U,hU,hUm⟩ := full_finite_tests_forces_ultrafilter F W marg pos
  refine ⟨U,?_,hUm,?_⟩
  · intro A
    have nm := all_events_completed_of_tape_determinacy ad μ (D ⁻¹' A)
    change μ (D ⁻¹' A) = 1 ↔ A ∈ (U : Filter (ℕ → ActualDegrees))
    rw [hU]
    exact (mem_ae_iff_prob_eq_one₀ nm).symm
  · intro V hV
    apply candidate_with_same_finite_marginals_unique U V W
      (ultrafilter_countable_meets ad V) hV
    intro A hA
    apply pos A
    rw [← hU]
    exact Ultrafilter.compl_notMem_iff.mpr hA

#print axioms printed_determination_by_finite_marginals_8_6_1

end InvariantsUniversality.InvariantChoice.FiniteMarginalsRecovery
