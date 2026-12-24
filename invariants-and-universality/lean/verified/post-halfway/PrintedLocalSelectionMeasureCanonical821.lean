import PrintedLocalSelectionMeasureBans821
import PrintedRawMissingFairSplit841

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

def feasibleNatPrefix (S : (ℕ→ℕ)→Prop) {n : ℕ} (p : Fin n→ℕ) : Prop :=
  ∃ b,S b ∧ ∀ i : Fin n,b i=p i

theorem extendibleNatPrefix (S : (ℕ→ℕ)→Prop) {n : ℕ} {p : Fin n→ℕ}
    (hp : feasibleNatPrefix S p) : ∃ k,feasibleNatPrefix S (Fin.snoc p k) := by
  obtain ⟨b,hb,h⟩ := hp
  refine ⟨b n,b,hb,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp
  · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using h j

def leastNatExtension (S : (ℕ→ℕ)→Prop) {n : ℕ} {p : Fin n→ℕ}
    (hp : feasibleNatPrefix S p) : ℕ := by
  classical
  exact Nat.find (extendibleNatPrefix S hp)

theorem leastNatExtension_spec (S : (ℕ→ℕ)→Prop) {n : ℕ} {p : Fin n→ℕ}
    (hp : feasibleNatPrefix S p) : feasibleNatPrefix S (Fin.snoc p (leastNatExtension S hp)) := by
  classical
  exact Nat.find_spec (extendibleNatPrefix S hp)

def leastNatStages (S : (ℕ→ℕ)→Prop) (live : ∃ b,S b) :
    (n : ℕ)→{p : Fin n→ℕ // feasibleNatPrefix S p}
  | 0 => ⟨fun i=>Fin.elim0 i,by obtain ⟨b,h⟩ := live; exact ⟨b,h,fun i=>Fin.elim0 i⟩⟩
  | n+1 => let p := leastNatStages S live n
    ⟨Fin.snoc p.val (leastNatExtension S p.property),leastNatExtension_spec S p.property⟩

def leastNatBranch (S : (ℕ→ℕ)→Prop) (live : ∃ b,S b) (n : ℕ) : ℕ :=
  (leastNatStages S live (n+1)).val (Fin.last n)

theorem leastNatBranch_prefix (S : (ℕ→ℕ)→Prop) (live : ∃ b,S b) (n : ℕ) (i : Fin n) :
    leastNatBranch S live i=(leastNatStages S live n).val i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · change leastNatBranch S live j.val=
        Fin.snoc (α:=fun _=>ℕ) (leastNatStages S live n).val (leastNatExtension S (leastNatStages S live n).property) j.castSucc
      rw [Fin.snoc_castSucc]
      exact ih j

theorem leastNatBranch_feasible (S : (ℕ→ℕ)→Prop) (live : ∃ b,S b) (n : ℕ) :
    ∃ b,S b ∧ ∀ i : Fin n,b i=leastNatBranch S live i := by
  obtain ⟨b,hb,he⟩ := (leastNatStages S live n).property
  exact ⟨b,hb,fun i=>(he i).trans (leastNatBranch_prefix S live n i).symm⟩

def enumBanCode (n : ℕ) : ClopenCode := (Encodable.decode (α:=ClopenCode) n).getD ∅

theorem enumBanCode_encode (B : ClopenCode) : enumBanCode (Encodable.encode B)=B := by
  simp [enumBanCode]

def measureSelectionProjection (s : SelectionMeasureI) (ε : ℕ→ℝ≥0∞) : Set Tape :=
  {r | ∃ bans,measureLegalBans ε bans ∧ r=(fun n=>(measureSelectionBits s bans n).1)}

def branchReadingProp (s : SelectionMeasureI) (ε : ℕ→ℝ≥0∞) (r : Tape) (u : ℕ→ℕ) : Prop :=
  measureLegalBans ε (enumBanCode∘u) ∧ r=(fun n=>(measureSelectionBits s (enumBanCode∘u) n).1)

theorem branchReadingProp_live (s : SelectionMeasureI) (ε : ℕ→ℝ≥0∞) {r : Tape}
    (hr : r∈measureSelectionProjection s ε) : ∃ u,branchReadingProp s ε r u := by
  obtain ⟨bans,legal,he⟩ := hr
  refine ⟨fun n=>Encodable.encode (bans n),?_⟩
  have e : (enumBanCode∘fun n=>Encodable.encode (bans n))=bans := funext fun n=>enumBanCode_encode _
  exact ⟨e.symm ▸ legal,e.symm ▸ he⟩

theorem least_branch_reads_actual (s : SelectionMeasureI) (ε : ℕ→ℝ≥0∞) {r : Tape}
    (hr : r∈measureSelectionProjection s ε) :
    branchReadingProp s ε r
      (leastNatBranch (branchReadingProp s ε r) (branchReadingProp_live s ε hr)) := by
  let S := branchReadingProp s ε r
  let live := branchReadingProp_live s ε hr
  let u := leastNatBranch S live
  constructor
  · intro n
    obtain ⟨b,bh,bp⟩ := leastNatBranch_feasible S live (n+1)
    change fairHaar (enumBanCode (u n)).carrier≤ε n
    have en : b n=u n := bp (Fin.last n)
    rw [←en]
    exact bh.1 n
  · funext n
    obtain ⟨b,bh,bp⟩ := leastNatBranch_feasible S live n
    have e : (fun i : Fin n=>enumBanCode (b i))=(fun i : Fin n=>enumBanCode (u i)) :=
      funext fun i=>congrArg enumBanCode (bp i)
    have hh := congrFun bh.2 n
    change r n=(s n (fun i : Fin n=>enumBanCode (b i))).1 at hh
    rw [e] at hh
    exact hh

def measureSelectionWitness (s : SelectionMeasureI) (ε : ℕ→ℝ≥0∞) (r : Tape) : Tape := by
  classical
  exact if h : r∈measureSelectionProjection s ε then
    fun n=>(measureSelectionBits s (enumBanCode∘
      leastNatBranch (branchReadingProp s ε r) (branchReadingProp_live s ε h)) n).2
  else fun _=>false

theorem measureSelectionWitness_correct {R : Tape→Tape→Prop} {A : Set Tape}
    (s : SelectionMeasureI) (ε : ℕ→ℝ≥0∞) (win : MeasureSelectionWinningI R A ε s)
    {r : Tape} (hr : r∈measureSelectionProjection s ε) :
    r∈A ∧ R r (measureSelectionWitness s ε r) := by
  classical
  rw [measureSelectionWitness,dite_eq_left hr]
  obtain ⟨legal,e⟩ := least_branch_reads_actual s ε hr
  let u := enumBanCode∘leastNatBranch (branchReadingProp s ε r) (branchReadingProp_live s ε hr)
  have w := win u legal
  refine ⟨e.symm ▸ w.1,?_⟩
  exact (congrArg (fun y=>R y (fun n=>(measureSelectionBits s u n).2)) e).symm ▸ w.2.1

theorem local_selection_positive_borel_part (ad : RawTapeDeterminacy) (R : Tape→Tape→Prop)
    (total : ∀ r,∃ t,R r t) (det : MeasureSelectionGames R)
    (A : Set Tape) (mass : fairHaar A≠0) :
    ∃ (B : Set Tape) (g : Tape→Tape),MeasurableSet B ∧ Measurable g ∧ B⊆A ∧ fairHaar B≠0 ∧
      ∀ r∈B,R r (g r) := by
  obtain ⟨ε,pos,bound⟩ := choose_measure_selection_budget mass
  rcases det A ε pos bound with ⟨s,win⟩|⟨s,win⟩
  · let P := measureSelectionProjection s ε
    let g := measureSelectionWitness s ε
    have p0 : fairHaar P≠0 := measure_selection_positive_projection A ε pos s win
    have gm : AEMeasurable g fairHaar := rawTapeDet_aemeasurable ad fairHaar g
    let g' := gm.mk g
    let E := {r | g r=g' r}
    let S := P∩E
    have ec : fairHaar Eᶜ=0 := ae_iff.mp gm.ae_eq_mk
    have s0 : fairHaar S≠0 := (measure_inter_conull ec).trans_ne p0
    obtain ⟨B,sub,bm,eq⟩ := (rawTapeDet_nullMeasurable ad fairHaar S).exists_measurable_subset_ae_eq
    refine ⟨B,g',bm,gm.measurable_mk,?_ ,(measure_congr eq).trans_ne s0,?_⟩
    · exact fun r hr=>(measureSelectionWitness_correct s ε win (sub hr).1).1
    · intro r hr
      exact (sub hr).2 ▸ (measureSelectionWitness_correct s ε win (sub hr).1).2
  · exact ((no_measure_selection_II total A ε bound s) win).elim

#print axioms leastNatBranch_feasible
#print axioms local_selection_positive_borel_part
end
end InvariantsUniversality.Chapter8.LocalSelection
