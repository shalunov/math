import JPCube
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IsLUB
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Measure.Real
import SharpRepairFrontierMaps
import MeasureGeometry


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

theorem rawPush_finite (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] : IsFiniteMeasure (rawPush q ρ) := by
  constructor
  rw [rawPush_apply q h ρ,preimage_univ]
  exact measure_lt_top _ _

def RawRepresented (q : Ω→QuotientCarrier Y) (σ : Measure (QuotientCarrier Y)) : Prop :=
  ∃ ρ : Measure Ω, IsFiniteMeasure ρ ∧ rawPush q ρ=σ

theorem rawRepresented_zero (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q) :
    RawRepresented q 0 := by
  refine ⟨0,inferInstance,?_⟩
  ext1 B _
  rw [rawPush_apply q h 0]
  rfl

/-- A single actual finite raw mixture dominates the given countable bank. -/
theorem rawRepresented_countable_carrier (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q)
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (a : ℕ→Measure (QuotientCarrier Y)) (ha : ∀ n,RawRepresented q (a n))
    (hκ : ∀ n,a n≤κ) :
    ∃ η : Measure (QuotientCarrier Y),RawRepresented q η ∧ ∀ n,a n≪η := by
  choose ρ hρ e using ha
  let w (n : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹^(n+1)
  let base : Measure Ω := Measure.sum fun n=>w n • ρ n
  have hw (n : ℕ) : w n≠0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))
  have total : base univ≤κ univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc
      (∑' n,w n*ρ n univ)≤ ∑' n,w n*κ univ := by
        apply ENNReal.tsum_le_tsum
        intro n
        let := hρ n
        have hev : a n univ=ρ n univ := by rw [← e n,rawPush_apply q h (ρ n),preimage_univ]
        exact mul_le_mul_right ((hev ▸ hκ n univ) : ρ n univ≤κ univ) _
      _ = κ univ := by
        rw [ENNReal.tsum_mul_right]
        have he : ∑' n,w n=1 := by
          dsimp [w]
          simp_rw [pow_succ',ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        rw [he,one_mul]
  let : IsFiniteMeasure base := ⟨total.trans_lt (measure_lt_top _ _)⟩
  refine ⟨rawPush q base,⟨base,inferInstance,rfl⟩,fun n=>?_⟩
  have hDom : ρ n≪base := by
    apply Measure.AbsolutelyContinuous.mk
    intro A mA hA
    have H := Measure.le_sum (fun n=>w n • ρ n) n A
    rw [hA] at H
    change w n * ρ n A≤0 at H
    exact (mul_eq_zero.mp (le_antisymm H bot_le)).resolve_left (hw n)
  show a n≪rawPush q base
  intro B hB
  let := hρ n
  rw [rawPush_apply q h base] at hB
  rw [← e n,rawPush_apply q h (ρ n)]
  exact hDom hB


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


open Set Filter Function MeasureTheory
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.RawRepresentations
noncomputable section
universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω]

def rawHahnScore (α β : Measure (QuotientCarrier Y)) (A : Set (QuotientCarrier Y)) : ℝ :=
  α.real A-β.real A

theorem rawHahnScore_modular
    (α β : Measure (QuotientCarrier Y)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (A B : Set (QuotientCarrier Y)) :
    rawHahnScore α β (A∪B)+rawHahnScore α β (A∩B)=
      rawHahnScore α β A+rawHahnScore α β B := by
  have a := measureReal_union_add_inter (μ:=α) (s:=A) (quotient_measurable B)
  have b := measureReal_union_add_inter (μ:=β) (s:=A) (quotient_measurable B)
  dsimp only [rawHahnScore]
  linarith only [a,b]

theorem rawHahnScore_union_limit
    (α β : Measure (QuotientCarrier Y)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (A : ℕ→Set (QuotientCarrier Y)) (hA : Monotone A) :
    Tendsto (fun n=>rawHahnScore α β (A n)) atTop (𝓝 (rawHahnScore α β (⋃ n,A n))) := by
  apply Tendsto.sub <;>
    apply (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp <;>
    exact tendsto_measure_iUnion_atTop hA

theorem rawHahnScore_inter_limit
    (α β : Measure (QuotientCarrier Y)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (A : ℕ→Set (QuotientCarrier Y)) (hA : Antitone A) :
    Tendsto (fun n=>rawHahnScore α β (A n)) atTop (𝓝 (rawHahnScore α β (⋂ n,A n))) := by
  apply Tendsto.sub <;>
    apply (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp <;>
    exact tendsto_measure_iInter_atTop (fun n=>(quotient_measurable (A n)).nullMeasurableSet)
      hA ⟨0,measure_ne_top _ _⟩

theorem rawHahnApprox_by_compact [TopologicalSpace Ω]
    (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]
    (β : Measure (QuotientCarrier Y)) [IsFiniteMeasure β]
    (B : Set (QuotientCarrier Y)) (δ : ℝ) (hd : 0<δ) :
    ∃ K : Set Ω, IsCompact K ∧ rawHahnScore (rawPush q ρ) β B-δ <
      rawHahnScore (rawPush q ρ) β (q '' K) := by
  let := rawPush_finite q h ρ
  obtain ⟨A,hAB,mA,ha⟩ := (h ρ inferInstance B).exists_measurable_subset_ae_eq
  have hmass : (rawPush q ρ).real B=ρ.real A := by
    exact congrArg ENNReal.toReal ((rawPush_apply q h ρ B).trans (measure_congr ha).symm)
  by_cases H : ρ.real A-δ<0
  · refine ⟨∅,isCompact_empty,?_⟩
    rw [image_empty,rawHahnScore,rawHahnScore,measureReal_empty,measureReal_empty,sub_self,hmass]
    linarith only [H,measureReal_nonneg (μ:=β) (s:=B)]
  have hnonneg : 0≤ρ.real A-δ := le_of_not_gt H
  have hCut : ENNReal.ofReal (ρ.real A-δ)<ρ A := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ A)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg |>.mpr (sub_lt_self _ hd)
  obtain ⟨K,hKA,hK,hm⟩ := mA.exists_lt_isCompact_of_ne_top (measure_ne_top ρ A) hCut
  have hmR : ρ.real A-δ<ρ.real K := by
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top ρ K)).mpr hm
    rwa [ENNReal.toReal_ofReal hnonneg] at hh
  have hρq : ρ.real K≤(rawPush q ρ).real (q '' K) :=
    (measureReal_mono (subset_preimage_image q K)).trans_eq
      (congrArg ENNReal.toReal (rawPush_apply q h ρ (q '' K))).symm
  have bq : β.real (q '' K)≤β.real B := measureReal_mono (image_subset_iff.mpr (hKA.trans hAB))
  exact ⟨K,hK,by rw [rawHahnScore,rawHahnScore,hmass]; linarith only [hmR,hρq,bq]⟩

def codedHahnSet (q : Ω→QuotientCarrier Y) (K : ℕ→Set Ω) : Set (QuotientCarrier Y) :=
  ⋂ n : ℕ,⋃ k : ℕ,q '' K (n+k)

/-- A Hahn decomposition of a represented measure against an arbitrary
powerset law, with the positive side determined by a sequence of actual
raw compact sets. The maximizing sequence therefore uses only real
codes when the raw space is Cantor, not choice over powerset events. -/
theorem compact_coded_hahn [TopologicalSpace Ω]
    (q : Ω→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]
    (β : Measure (QuotientCarrier Y)) [IsFiniteMeasure β] :
    ∃ K : ℕ→Set Ω,(∀ n,IsCompact (K n)) ∧
      IsHahnDecomposition β (rawPush q ρ) (codedHahnSet q K) := by
  classical
  let α := rawPush q ρ
  let : IsFiniteMeasure α := rawPush_finite q h ρ
  let d := rawHahnScore α β
  let V := range d
  let M := sSup V
  let w (n : ℕ) : ℝ := (1/2 : ℝ)^n
  have wpos (n : ℕ) : 0<w n := pow_pos (by norm_num) _
  have hB : BddAbove V := ⟨α.real univ,by
    rintro _ ⟨B,rfl⟩
    exact (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (subset_univ _))⟩
  have bound (S : Set (QuotientCarrier Y)) : d S≤M := le_csSup hB (mem_range_self _)
  have near (n : ℕ) : ∃ K : Set Ω, IsCompact K ∧ M-w n<d (q '' K) := by
    have hh : M-w n/2<M := by linarith only [wpos n]
    obtain ⟨r,⟨B,rfl⟩,hB'⟩ := exists_lt_of_lt_csSup (range_nonempty d) hh
    obtain ⟨K,hK,hm⟩ := rawHahnApprox_by_compact q h ρ β B (w n/2) (by linarith only [wpos n])
    exact ⟨K,hK,by change d B-w n/2<d (q '' K) at hm; linarith only [hB',hm]⟩
  choose K hK hn using near
  let C (n : ℕ) := q '' K n
  let U (n k : ℕ) := ⋃ i∈Finset.range (k+1),C (n+i)
  have u0 (n : ℕ) : U n 0=C n := by simp [U]
  have uNext (n k : ℕ) : U n (k+1)=U n k ∪ C (n+(k+1)) := by
    ext x
    simp only [U,mem_iUnion,mem_union,Finset.mem_range]
    constructor
    · rintro ⟨i,hi,hm⟩
      by_cases h : i=k+1
      · exact Or.inr (h ▸ hm)
      · exact Or.inl ⟨i,by omega,hm⟩
    · rintro (⟨i,hi,hm⟩|hm)
      · exact ⟨i,by omega,hm⟩
      · exact ⟨k+1,by omega,hm⟩
  have uMono (n : ℕ) : Monotone (U n) := monotone_nat_of_le_succ fun k=>by
    rw [uNext]
    exact subset_union_left
  have wstep (n : ℕ) : w (n+1)=w n/2 := by
    dsimp [w]
    rw [pow_succ]; ring
  have du (n k : ℕ) : M-2*w n+w (n+k)≤d (U n k) := by
    induction k with
    | zero =>
      rw [u0,Nat.add_zero]
      exact (by linarith only [hn n] : M-2*w n+w n≤d (C n))
    | succ k ih =>
      rw [uNext,Nat.add_succ,wstep]
      have hmod := rawHahnScore_modular α β (U n k) (C (n+(k+1)))
      have hle := bound (U n k∩C (n+(k+1)))
      have hk := hn (n+(k+1))
      change d (U n k∪C (n+(k+1)))+d (U n k∩C (n+(k+1)))=d (U n k)+d (C (n+(k+1))) at hmod
      change M-w (n+(k+1))<d (C (n+(k+1))) at hk
      rw [Nat.add_succ,wstep] at hk
      simp only [Nat.add_succ] at hmod hle
      linarith only [ih,hmod,hle,hk]
  let A (n : ℕ) := ⋃ k : ℕ,C (n+k)
  have uLimit (n : ℕ) : (⋃ k,U n k)=A n := by
    ext x
    simp only [U,A,mem_iUnion]
    constructor
    · rintro ⟨k,i,_,hi⟩
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,i,Finset.mem_range.mpr (Nat.lt_succ_self _),hi⟩
  have dA (n : ℕ) : M-2*w n≤d (A n) := by
    have hlim := rawHahnScore_union_limit α β (U n) (uMono n)
    rw [uLimit] at hlim
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall
      (fun k=>(le_add_of_nonneg_right (wpos (n+k)).le).trans (du n k)))
  have am : Antitone A := by
    intro m n hmn x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have he : m+((n-m)+k)=n+k := by omega
    exact mem_iUnion.mpr ⟨(n-m)+k,by rw [he]; exact hk⟩
  let D := codedHahnSet q K
  have wlim : Tendsto w atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have lowerLim : Tendsto (fun n=>M-2*w n) atTop (𝓝 M) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds.sub (wlim.const_mul (2:ℝ)))
  have upperLim : Tendsto (fun n=>d (A n)) atTop (𝓝 (d D)) :=
    rawHahnScore_inter_limit α β A am
  have maxD : d D=M := (bound D).antisymm
    (le_of_tendsto_of_tendsto' lowerLim upperLim dA)
  have good (S : Set (QuotientCarrier Y)) (hS : S⊆D) : β S≤α S := by
    have ht := rawHahnScore_modular α β (D\S) S
    have hOr : (D\S) ∪ S=D := sdiff_union_of_subset hS
    have hz : (D\S)∩S=∅ := disjoint_sdiff_left.inter_eq
    rw [hOr,hz] at ht
    simp only [rawHahnScore,measureReal_empty,sub_self,add_zero] at ht
    have h' := bound (D\S)
    change α.real (D\S)-β.real (D\S)≤M at h'
    change α.real D-β.real D=M at maxD
    have hj : β.real S≤α.real S := by linarith only [ht,h',maxD]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hj
  have bad (S : Set (QuotientCarrier Y)) (hS : S⊆Dᶜ) : α S≤β S := by
    have ht := rawHahnScore_modular α β D S
    have hz : D∩S=∅ := (disjoint_compl_right.mono_right hS).inter_eq
    rw [hz] at ht
    simp only [rawHahnScore,measureReal_empty,sub_self,add_zero] at ht
    have h' := bound (D∪S)
    change α.real (D∪S)-β.real (D∪S)≤M at h'
    change α.real D-β.real D=M at maxD
    have hj : α.real S≤β.real S := by linarith only [ht,h',maxD]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hj
  refine ⟨K,hK,quotient_measurable D,?_,?_⟩
  · apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
    exact good (S∩D) inter_subset_right
  · apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
    exact bad (S∩Dᶜ) inter_subset_right

#print axioms compact_coded_hahn
end
end InvariantsUniversality.Chapter8.RawRepresentations


open Set Filter Function MeasureTheory
open InvariantsUniversality.Transport.Transfer
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawRepresentations
noncomputable section
universe v

abbrev RawTape := JPCube.Cantor

variable {Y : Type v}

theorem rawDominated_moments_finite
    (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure RawTape) [IsFiniteMeasure ρ]
    (σ : Measure (QuotientCarrier Y)) (hs : σ≤rawPush q ρ)
    (F : Finset (Set (QuotientCarrier Y))) :
    ∃ θ : Measure RawTape, θ≤ρ ∧
      ∀ B∈F,θ (q ⁻¹' B)=σ B := by
  classical
  let V := F → Bool
  let r (x : QuotientCarrier Y) : V := fun B=>decide (x∈(B : Set (QuotientCarrier Y)))
  have mr : Measurable r := fun B _=>quotient_measurable (r ⁻¹' B)
  have mqr : NullMeasurable (r∘q) ρ := fun B _=>h ρ inferInstance (r ⁻¹' B)
  let g := mqr.aemeasurable.mk (r∘q)
  have mg : Measurable g := mqr.aemeasurable.measurable_mk
  have eg : (r∘q)=ᵐ[ρ] g := mqr.aemeasurable.ae_eq_mk
  have push_eq (θ : Measure RawTape) (ht : θ≤ρ) : θ.map g=(rawPush q θ).map r := by
    let : IsFiniteMeasure θ := isFiniteMeasure_of_le ρ ht
    ext1 C mC
    rw [Measure.map_apply mg mC,Measure.map_apply mr mC,rawPush_apply q h θ]
    exact measure_congr (Filter.Eventually.mono (ht.absolutelyContinuous.ae_eq eg)
      (fun x hx=>by
        change (g x∈C)=(r (q x)∈C)
        rw [← hx]
        rfl))
  have hs' : σ.map r≤ρ.map g := by
    rw [push_eq ρ le_rfl]
    exact Measure.map_mono hs mr
  obtain ⟨θ,ht,he⟩ := InvariantsAndUniversality.MeasureExtensions.exists_le_with_map_eq g mg ρ
    (σ.map r) hs'
  let : IsFiniteMeasure θ := isFiniteMeasure_of_le ρ ht
  have hmap : (rawPush q θ).map r=σ.map r := (push_eq θ ht).symm.trans he
  refine ⟨θ,ht,fun B hB=>?_⟩
  let C : Set V := {a | a ⟨B,hB⟩=true}
  have mC : MeasurableSet C := measurableSet_eq_fun
    (measurable_pi_apply (⟨B,hB⟩ : F) : Measurable (fun a : V=>a ⟨B,hB⟩)) measurable_const
  have eq : r ⁻¹' C=B := by ext x; simp [r,C]
  have heq := congrArg (fun μ : Measure V=>μ C) hmap
  rw [Measure.map_apply mr mC,Measure.map_apply mr mC,eq,rawPush_apply q h θ] at heq
  exact heq

/-- A physically dominated raw realization of any dominated quotient law.
The finite cuts are literal Boolean records, and the closed constraints
live in one compact metrizable dominated box over Cantor. -/
theorem rawRepresented_of_le_by_compact (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure RawTape) [IsFiniteMeasure ρ]
    (σ : Measure (QuotientCarrier Y)) (hs : σ≤rawPush q ρ) :
    RawRepresented q σ := by
  classical
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace RawTape := PolishSpace.mk
  let R : FiniteMeasure RawTape := ⟨ρ,inferInstance⟩
  let A (B : Set (QuotientCarrier Y)) (z : Dominated R) :=
    (rawPush q (z.row : Measure RawTape)).real B
  have hA (B : Set (QuotientCarrier Y)) : Continuous (A B) := by
    obtain ⟨C,_,mC,qC⟩ := (h ρ inferInstance B).exists_measurable_subset_ae_eq
    have he (z : Dominated R) : A B z=(z.row : Measure RawTape).real C := by
      unfold A Measure.real
      rw [rawPush_apply q h (z.row : Measure RawTape)]
      exact congrArg ENNReal.toReal (measure_congr (z.row_le.absolutelyContinuous.ae_eq qC.symm))
    rw [show A B=(fun z : Dominated R=>(z.row : Measure RawTape).real C) from funext he]
    exact dominated_continuous_evalReal R mC
  let Q (F : Finset (Set (QuotientCarrier Y))) : Set (Dominated R) :=
    ⋂ B ∈ F,{z | A B z=σ.real B}
  have cls (F : Finset (Set (QuotientCarrier Y))) : IsClosed (Q F) :=
    isClosed_iInter fun B=>isClosed_iInter fun _=>isClosed_eq (hA B) continuous_const
  have ne (F : Finset (Set (QuotientCarrier Y))) : (Q F).Nonempty := by
    obtain ⟨θ,hθ,hep⟩ := rawDominated_moments_finite q h ρ σ hs F
    let z : Dominated R := ⟨⟨θ,isFiniteMeasure_of_le ρ hθ⟩,hθ⟩
    refine ⟨z,mem_iInter.mpr fun B=>mem_iInter.mpr fun mB=>?_⟩
    change (rawPush q θ).real B=σ.real B
    let : IsFiniteMeasure θ := isFiniteMeasure_of_le ρ hθ
    unfold Measure.real
    rw [rawPush_apply q h θ,hep B mB]
  have dd : Directed (· ⊇ ·) Q := by
    intro F G
    refine ⟨F∪G,?_,?_⟩
    · intro z hz
      exact mem_iInter.mpr (fun B=>mem_iInter.mpr fun hB=>
        mem_iInter.mp (mem_iInter.mp hz B) (Finset.mem_union_left G hB))
    · intro z hz
      exact mem_iInter.mpr (fun B=>mem_iInter.mpr fun hB=>
        mem_iInter.mp (mem_iInter.mp hz B) (Finset.mem_union_right F hB))
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Q dd ne (fun F=>(cls F).isCompact) cls
  let θ : Measure RawTape := z.row
  let : IsFiniteMeasure (rawPush q ρ) := rawPush_finite q h ρ
  let : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hs
  let : IsFiniteMeasure (rawPush q θ) := rawPush_finite q h θ
  refine ⟨θ,inferInstance,?_⟩
  ext1 B _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hz {B}) B) (Finset.mem_singleton_self B)

#print axioms rawRepresented_of_le_by_compact
end
end InvariantsUniversality.Chapter8.RawRepresentations


open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawRepresentations
noncomputable section

universe v
variable {Y : Type v}

theorem rawPush_smul_finite (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (ρ : Measure RawTape) [IsFiniteMeasure ρ] (c : ℝ≥0∞) (hc : c≠∞) :
    rawPush q (c • ρ)=c • rawPush q ρ := by
  let : IsFiniteMeasure (c • ρ) := ρ.smul_finite hc
  ext1 A _
  rw [rawPush_apply q h (c • ρ),Measure.smul_apply,Measure.smul_apply,rawPush_apply q h ρ]

theorem rawRepresented_sum_finite (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (σ : ℕ→Measure (QuotientCarrier Y)) (hf : IsFiniteMeasure (Measure.sum σ))
    (hr : ∀ n,RawRepresented q (σ n)) : RawRepresented q (Measure.sum σ) := by
  choose ρ fin e using hr
  let : IsFiniteMeasure (Measure.sum ρ) := ⟨by
    have hm (n : ℕ) : ρ n univ=σ n univ := by
      let := fin n
      rw [← e n,rawPush_apply q h (ρ n),preimage_univ]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hm]
    rw [← Measure.sum_apply _ MeasurableSet.univ]
    exact hf.measure_univ_lt_top⟩
  refine ⟨Measure.sum ρ,inferInstance,?_⟩
  ext1 B _
  rw [rawPush_apply q h (Measure.sum ρ),
    Measure.sum_apply₀ ρ (h (Measure.sum ρ) inferInstance B),
    Measure.sum_apply _ (quotient_measurable B)]
  congr 1
  ext n
  let := fin n
  rw [← e n,rawPush_apply q h (ρ n)]

def countFactor (n : ℕ) : ℝ≥0∞ := ((n+1:ℕ):ℝ≥0∞)

theorem countFactor_ne_zero (n : ℕ) : countFactor n≠0 := by unfold countFactor; positivity

theorem countFactor_ne_top (n : ℕ) : countFactor n≠∞ := by simp [countFactor]

theorem zero_of_le_all_countFactor {x y : ℝ≥0∞} (hx : x≠∞) (hy : y≠∞)
    (h : ∀ n,countFactor n*x≤y) : x=0 := by
  by_contra! h0
  have hpos : 0<x.toReal := ENNReal.toReal_pos h0 hx
  obtain ⟨n,hn⟩ := exists_nat_gt (y.toReal/x.toReal)
  have he : y.toReal/x.toReal < ((n+1:ℕ):ℝ) := hn.trans_le (by exact_mod_cast Nat.le_succ n)
  have ht := (div_lt_iff₀ hpos).mp he
  have bad := ENNReal.toReal_mono hy (h n)
  rw [ENNReal.toReal_mul, countFactor, ENNReal.toReal_natCast] at bad
  exact ht.not_ge bad

theorem rawRepresented_of_ac_coded (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    {σ η : Measure (QuotientCarrier Y)} [IsFiniteMeasure σ]
    (rη : RawRepresented q η) (hσ : σ≪η) : RawRepresented q σ := by
  obtain ⟨ρ,hρ,e⟩ := rη
  let := hρ
  let : IsFiniteMeasure η := e ▸ rawPush_finite q h ρ
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace RawTape := PolishSpace.mk
  have existsCuts (n : ℕ) :
      ∃ K : ℕ→Set RawTape,(∀ j,IsCompact (K j)) ∧
        IsHahnDecomposition σ (countFactor n • η) (codedHahnSet q K) := by
    let : IsFiniteMeasure (countFactor n • ρ) := ρ.smul_finite (countFactor_ne_top n)
    have ⟨K,hK,hdec⟩ := compact_coded_hahn q h (countFactor n • ρ) σ
    rw [rawPush_smul_finite q h ρ _ (countFactor_ne_top n),e] at hdec
    exact ⟨K,hK,hdec⟩
  choose K hK hd using existsCuts
  let P (n : ℕ) := codedHahnSet q (K n)
  let U := ⋃ n,P n
  have etaU : η Uᶜ=0 := by
    apply zero_of_le_all_countFactor (measure_ne_top _ _) (measure_ne_top σ univ)
    intro n
    have hsub : Uᶜ⊆(P n)ᶜ := compl_subset_compl.mpr (subset_iUnion P n)
    have HT := (hd n).ge_on_compl Uᶜ
    rw [Measure.restrict_apply (quotient_measurable _),Measure.restrict_apply (quotient_measurable _),
      inter_eq_left.mpr hsub,Measure.smul_apply] at HT
    exact HT.trans (measure_mono (subset_univ _))
  let S (n : ℕ) := disjointed P n
  let σn (n : ℕ) := σ.restrict (S n)
  have sumEq : Measure.sum σn=σ := by
    rw [show (Measure.sum σn) = Measure.sum (fun n=>σ.restrict (S n)) from rfl,
      ← Measure.restrict_iUnion (disjoint_disjointed P) (fun n=>quotient_measurable (S n))]
    rw [show (⋃ n,S n)=U from iUnion_disjointed]
    exact Measure.restrict_eq_self_of_ae_mem (show U∈ae σ from mem_ae_iff.mpr (hσ etaU))
  have rep (n : ℕ) : RawRepresented q (σn n) := by
    have hB : σn n≤countFactor n • η := by
      refine (Measure.restrict_mono (disjointed_subset P n) le_rfl).trans ?_
      exact (hd n).le_on.trans Measure.restrict_le_self
    let : IsFiniteMeasure (countFactor n • ρ) := ρ.smul_finite (countFactor_ne_top n)
    exact rawRepresented_of_le_by_compact q h (countFactor n • ρ) (σn n)
      (by rw [rawPush_smul_finite q h ρ _ (countFactor_ne_top n),e]; exact hB)
  rw [← sumEq]
  exact rawRepresented_sum_finite q h σn (sumEq.symm ▸ (inferInstance : IsFiniteMeasure σ)) rep

theorem raw_carrier_support_coded (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (κ η : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] (rη : RawRepresented q η) :
    ∃ U : Set (QuotientCarrier Y),η Uᶜ=0 ∧ RawRepresented q (κ.restrict U) := by
  obtain ⟨ρ,hρ,e⟩ := rη
  let := hρ
  let : IsFiniteMeasure η := e ▸ rawPush_finite q h ρ
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace RawTape := PolishSpace.mk
  let c (n : ℕ) := (countFactor n)⁻¹
  have c0 (n : ℕ) : c n≠0 := ENNReal.inv_ne_zero.mpr (countFactor_ne_top n)
  have ct (n : ℕ) : c n≠∞ := ENNReal.inv_ne_top.mpr (countFactor_ne_zero n)
  have existsCuts (n : ℕ) : ∃ K : ℕ→Set RawTape,(∀ j,IsCompact (K j)) ∧
      IsHahnDecomposition (c n • κ) η (codedHahnSet q K) := by
    let : IsFiniteMeasure (c n • κ) := κ.smul_finite (ct n)
    obtain ⟨K,hK,hd⟩ := compact_coded_hahn q h ρ (c n • κ)
    exact ⟨K,hK,e ▸ hd⟩
  choose K hK hd using existsCuts
  let P (n : ℕ) := codedHahnSet q (K n)
  let U := ⋃ n,P n
  have etaU : η Uᶜ=0 := by
    apply zero_of_le_all_countFactor (measure_ne_top _ _) (measure_ne_top κ univ)
    intro n
    have hsub : Uᶜ⊆(P n)ᶜ := compl_subset_compl.mpr (subset_iUnion P n)
    have HT := (hd n).ge_on_compl Uᶜ
    rw [Measure.restrict_apply (quotient_measurable _),Measure.restrict_apply (quotient_measurable _),
      inter_eq_left.mpr hsub,Measure.smul_apply] at HT
    calc
      countFactor n * η Uᶜ ≤ countFactor n * (c n * κ Uᶜ) := mul_le_mul_right HT _
      _ = κ Uᶜ := by rw [← mul_assoc,show countFactor n*c n=1 from
           ENNReal.mul_inv_cancel (countFactor_ne_zero n) (countFactor_ne_top n),one_mul]
      _ ≤ κ univ := measure_mono (subset_univ _)
  refine ⟨U,etaU,rawRepresented_of_ac_coded q h ⟨ρ,hρ,e⟩ ?_⟩
  intro B hB
  rw [Measure.restrict_apply (quotient_measurable _)]
  change κ (B∩⋃ n,P n)=0
  rw [inter_iUnion]
  apply measure_iUnion_null
  intro n
  have hη : η (B∩P n)=0 := measure_mono_null inter_subset_left hB
  have hh := (hd n).le_on B
  rw [Measure.restrict_apply (quotient_measurable _),Measure.restrict_apply (quotient_measurable _),
    Measure.smul_apply,hη] at hh
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hh)).resolve_left (c0 n)

theorem raw_max_in_carrier_coded (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (κ η : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] (rη : RawRepresented q η) :
    ∃ R : Measure (QuotientCarrier Y),RawRepresented q R ∧ R≤κ ∧
      ∀ σ : Measure (QuotientCarrier Y),σ≤κ → σ≪η → σ≤R := by
  obtain ⟨U,hU,rU⟩ := raw_carrier_support_coded q h κ η rη
  refine ⟨κ.restrict U,rU,Measure.restrict_le_self,fun σ hσ hh=>?_⟩
  have he : σ.restrict U=σ := Measure.restrict_eq_self_of_ae_mem
    (show U∈ae σ from mem_ae_iff.mpr (hh hU))
  exact he ▸ Measure.restrict_mono Subset.rfl hσ

#print axioms rawRepresented_of_ac_coded
#print axioms raw_max_in_carrier_coded
end
end InvariantsUniversality.Chapter8.RawRepresentations


open Set Filter Function MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawRepresentations
noncomputable section
universe v

variable {Y : Type v}

/-- Maximize against the original raw witnesses. Every countable choice
here ranges over codes of finite Borel laws on Cantor, never arbitrary
laws or subsets of the quotient powerset. -/
theorem rawLargestRepresented_coded (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] :
    ∃ R : Measure (QuotientCarrier Y),RawRepresented q R ∧ R≤κ ∧
      ∀ σ : Measure (QuotientCarrier Y),RawRepresented q σ → σ≤κ → σ≤R := by
  let V := {a : ℝ≥0∞ | ∃ ρ : Measure RawTape,IsFiniteMeasure ρ ∧
      rawPush q ρ≤κ ∧ (rawPush q ρ) univ=a}
  have memV {σ : Measure (QuotientCarrier Y)} (rσ : RawRepresented q σ) (hσ : σ≤κ) :
      σ univ∈V := by
    obtain ⟨ρ,fin,eq⟩ := rσ
    exact ⟨ρ,fin,eq.symm ▸ hσ,congrArg (fun η : Measure (QuotientCarrier Y)=>η univ) eq⟩
  have hne : V.Nonempty := ⟨0,(show (0 : Measure (QuotientCarrier Y)) univ∈V from
    memV (rawRepresented_zero q h) (Measure.zero_le _))⟩
  have hB : BddAbove V := ⟨κ univ,by rintro _ ⟨ρ,_,hρ,rfl⟩; exact hρ univ⟩
  obtain ⟨s,_,hs,sm⟩ := exists_seq_tendsto_sSup hne hB
  choose ρ hf hb he using sm
  let a (n : ℕ) := rawPush q (ρ n)
  obtain ⟨η,rη,hη⟩ := rawRepresented_countable_carrier q h κ a (fun n=>⟨ρ n,hf n,rfl⟩) hb
  obtain ⟨R,rR,hR,hmax⟩ := raw_max_in_carrier_coded q h κ η rη
  have mass : R univ=sSup V := by
    apply le_antisymm (le_sSup (memV rR hR))
    exact le_of_tendsto hs (Filter.Eventually.of_forall
      (fun n=>(he n).symm.trans_le (hmax (a n) (hb n) (hη n) univ)))
  refine ⟨R,rR,hR,fun σ rσ bσ=>?_⟩
  let c (n : ℕ) := if n=0 then R else σ
  have cz : c 0=R := ite_eq_left rfl
  have co : c 1=σ := ite_eq_right (by decide)
  have rc (n : ℕ) : RawRepresented q (c n) := by dsimp [c]; split <;> assumption
  have bc (n : ℕ) : c n≤κ := by dsimp [c]; split <;> assumption
  obtain ⟨ξ,rξ,hξ⟩ := rawRepresented_countable_carrier q h κ c rc bc
  obtain ⟨U,rU,hU,hUma⟩ := raw_max_in_carrier_coded q h κ ξ rξ
  have hRU : R≤U := hUma R hR (cz ▸ hξ 0)
  have hσU : σ≤U := hUma σ bσ (co ▸ hξ 1)
  have hmass : U univ≤R univ := mass ▸ le_sSup (memV rU hU)
  let : IsFiniteMeasure R := isFiniteMeasure_of_le κ hR
  exact (Measure.eq_of_le_of_measure_univ_eq hRU (le_antisymm (hRU univ) hmass)).symm ▸ hσU

theorem rawCompactAvoidance_coded (q : RawTape→QuotientCarrier Y) (h : RawTraceCompletion q)
    (τ : Measure (QuotientCarrier Y)) [IsFiniteMeasure τ]
    (pure : ∀ σ : Measure (QuotientCarrier Y),RawRepresented q σ → σ≤τ → σ=0)
    (ρ : Measure RawTape) [IsProbabilityMeasure ρ] (ε : ℝ≥0∞) (hε : 0<ε) :
    ∃ K : Set RawTape,IsCompact K ∧ 1-ε < ρ K ∧ τ (q '' K)=0 := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace RawTape := PolishSpace.mk
  obtain ⟨B,bη,hrep⟩ := raw_carrier_support_coded q h τ (rawPush q ρ) ⟨ρ,inferInstance,rfl⟩
  have zer := pure (τ.restrict B) hrep Measure.restrict_le_self
  have bτ : τ B=0 := by
    have he := congrArg (fun μ : Measure (QuotientCarrier Y)=>μ univ) zer
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at he
    exact he
  have br : ρ (q ⁻¹' B)ᶜ=0 := by
    rw [← preimage_compl,← rawPush_apply q h ρ]
    exact bη
  obtain ⟨A,AB,mA,hA⟩ := (h ρ inferInstance B).exists_measurable_subset_ae_eq
  have hfull : q ⁻¹' B =ᵐ[ρ] (univ : Set RawTape) :=
    Filter.Eventually.mono (show ∀ᵐ x ∂ρ,x∈q ⁻¹' B from mem_ae_iff.mpr br)
      (fun _ hx=>propext (iff_of_true hx trivial))
  have mfull : ρ A=1 := (measure_congr (hA.trans hfull)).trans measure_univ
  have hl : 1-ε<ρ A := by
    rw [mfull]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
  obtain ⟨K,KA,hK,hρ'⟩ := mA.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hl
  exact ⟨K,hK,hρ',measure_mono_null (image_subset_iff.mpr (KA.trans AB)) bτ⟩

/-- The local countable games needed in the ZF+AD section supply actual
completed evaluation of every quotient trace. All subsequent selections
of raw laws or Hahn witnesses are selections of real codes. -/
theorem printed_rawComparisons_8_4_2
    (q : RawTape→QuotientCarrier Y) (_hq : Surjective q)
    (_hcount : ∀ y, (q ⁻¹' {y}).Countable) (det : RawTraceBudgetDetermined q)
    (κ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure κ] :
    (∃ R : Measure (QuotientCarrier Y),RawRepresented q R ∧ R≤κ ∧
      ∀ σ : Measure (QuotientCarrier Y),RawRepresented q σ → σ≤κ → σ≤R) ∧
    (∀ (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ],
      (∀ σ : Measure (QuotientCarrier Y),RawRepresented q σ → σ≤τ → σ=0) →
      ∀ (ρ : Measure RawTape) [IsProbabilityMeasure ρ], ∀ ε : ℝ≥0∞,0<ε →
        ∃ K : Set RawTape,IsCompact K ∧ 1-ε < ρ K ∧ τ (q '' K)=0) := by
  let h := rawTraceCompletion_from_concrete_budget_determinacy q det
  exact ⟨rawLargestRepresented_coded q h κ,
    fun τ _ pure ρ _ ε hε=>rawCompactAvoidance_coded q h τ pure ρ ε hε⟩

#print axioms printed_rawComparisons_8_4_2
end
end InvariantsUniversality.Chapter8.RawRepresentations


open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.RawBudgetGame
noncomputable section

/-- Real model of the game alphabet: ordinary countable moves. Inject
this alphabet into naturals; unused naturals and wrong-player letters
lose at their first occurrence in the usual total-game presentation. -/
def budgetGame_natAlphabet : (Claim⊕Bool) ↪ ℕ := by
  let : Encodable (Claim⊕Bool) := Encodable.ofCountable _
  exact ⟨Encodable.encode,Encodable.encode_injective⟩

/-- All actual legal histories leave a legal move for the first player.
There are no implicit finite terminal rules other than illegality. -/
theorem budgetGame_claim_available (ρ : Measure Tape) [IsProbabilityMeasure ρ]
    (v : ℚ) (hv : 0<v) (hV : (v:ℝ)<1) (agrees : History→Round→Prop)
    {H : History} (h : LegalFollowing ρ v agrees H) : ∃ c,LegalClaim ρ v H c := by
  obtain ⟨_,hip⟩ := lawful_budget_guard ρ v hv
    (show (v:ℝ)<cylMass ρ [] by rwa [cylMass,rawCylinder_empty,probReal_univ]) agrees h
  let δ := (cylMass ρ (bitsOf H)-(historyBudget v H:ℝ))/4
  have hd : 0<δ := by dsimp [δ]; linarith only [hip]
  have approx (b : Bool) :
      ∃ r : ℚ,0≤r ∧ (r=0 ∨ (r:ℝ)<cylMass ρ (bitsOf H++[b])) ∧
      cylMass ρ (bitsOf H++[b])-δ<(r:ℝ) := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ:=ρ) (s:=rawCylinder (bitsOf H++[b]))) with e|pos
    · refine ⟨0,le_rfl,Or.inl rfl,?_⟩
      change 0=cylMass ρ (bitsOf H++[b]) at e
      rw [← e,Rat.cast_zero]
      linarith only [hd]
    · change 0<cylMass ρ (bitsOf H++[b]) at pos
      obtain ⟨r,lo,hi⟩ := exists_rat_btwn (max_lt pos (sub_lt_self _ hd))
      exact ⟨r,by exact_mod_cast (le_max_left _ _).trans lo.le,
        Or.inr hi,(le_max_right _ _).trans_lt lo⟩
  choose c hc₀ hc₁ hc₂ using approx
  refine ⟨c,fun b=>⟨hc₀ b,hc₁ b⟩,?_⟩
  have hm := cylMass_sum ρ (bitsOf H)
  have a := hc₂ false
  have b := hc₂ true
  dsimp [δ] at a b
  exact_mod_cast (show (historyBudget v H:ℝ)≤(c false:ℝ)+(c true:ℝ) by
    linarith only [a,b,hm,hip])

theorem budgetGame_answer_available (ρ : Measure Tape)
    (v : ℚ) (hv : 0<v) (hV : (v:ℝ)<cylMass ρ []) (agrees : History→Round→Prop)
    {H : History} (h : LegalFollowing ρ v agrees H) (c : Claim)
    (legal : LegalClaim ρ v H c) : ∃ b, 0<c b := by
  have h0 := (lawful_budget_guard ρ v hv hV agrees h).1
  have hh := legal.2
  by_contra! nh
  linarith only [h0,hh,nh false,nh true]

#print axioms budgetGame_natAlphabet
#print axioms budgetGame_claim_available
#print axioms budgetGame_answer_available
end
end InvariantsUniversality.Chapter8.RawBudgetGame
