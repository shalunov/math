import Mathlib.Order.Filter.AtTopBot.Basic
import IUGregoryNamedEqualityStock

open Set Function Filter
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

/-- One checked local obligation; no completed expansion or model
on the final carrier is assumed. -/
structure Request (Q : State→Prop) : Prop where
  step : ∀ A : State, ∃ B : State, B.Refines A ∧ Q B

/-- Execute every requested move in its actual scheduled order. -/
noncomputable def run (A : State) (Q : ℕ→State→Prop) (h : ∀ n, Request (Q n)) :
    ℕ→State
  | 0 => A
  | n+1 => Classical.choose ((h n).step (run A Q h n))

theorem run_step (A : State) (Q : ℕ→State→Prop) (h : ∀ n, Request (Q n)) (n : ℕ) :
    (run A Q h (n+1)).Refines (run A Q h n) ∧ Q n (run A Q h (n+1)) :=
  Classical.choose_spec ((h n).step (run A Q h n))

theorem run_refines_of_le (A : State) (Q : ℕ→State→Prop) (h : ∀ n, Request (Q n))
    {i j : ℕ} (e : i≤j) : (run A Q h j).Refines (run A Q h i) := by
  induction e with
  | refl => exact refines_refl _
  | @step j _ ih => exact refines_trans (run_step A Q h j).1 ih

theorem scheduled_countable (A : State) {K : Type v} (Q : K→State→Prop)
    (e : ℕ→K) (he : Surjective e) (h : ∀ k, Request (Q k)) :
    ∃ H : ℕ→State,
      H 0=A ∧ (∀ ⦃i j⦄, i≤j→(H j).Refines (H i)) ∧ ∀ k, ∃ i, Q k (H i) := by
  use run A (Q∘e) (fun n=>h (e n))
  refine ⟨rfl,fun _ _ hle=>run_refines_of_le A (Q∘e) (fun n=>h (e n)) hle,fun k=>?_⟩
  obtain ⟨n,rfl⟩ := he k
  exact ⟨n+1,(run_step A (Q∘e) (fun i=>h (e i)) n).2⟩

/-- These are the actual persistent per-formula requests. A negative
conjunction must name a negative child, and a positive existential
must name a genuine witness on the original carrier. -/
def FormulaSolved (A : State) {n : ℕ} (p : Formula n) (t : Fin n→D) : Prop :=
  (A.Forces p t ∨ A.Forces p.neg t) ∧
    match p with
    | .conjunction ps => A.Forces p t ∨ ∃ j, A.Forces (ps j).neg t
    | .existsOne p => A.Forces (Formula.existsOne p).neg t ∨
        ∃ a : D, A.Forces p (Fin.snoc t a)
    | _ => True

/-- Take one actual provisional reading at every stage, all of them
genuine models of that stage's exact commitment. -/
noncomputable def readings (H : ℕ→State) (M : ∀ i,(H i).Reading) : HenkinReadings ℕ D where
  carrier i := (M i).Carrier
  tape i := (M i).tape
  names i := (M i).readName

theorem readings_truth (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄, i≤j→(H j).Refines (H i))
    {n : ℕ} {p : Formula n} {t : Fin n→D} {i : ℕ}
    (hp : (H i).Forces p t) : (readings H M).truth atTop p t := by
  exact eventually_atTop.mpr ⟨i,fun j hj=>(M j).read_forced (hp.mono (hH hj))⟩

/-- Actual Tarski coherence is produced by fair local work and
provisional truth, not postulated as a final satisfaction table. -/
theorem readings_coherent (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄, i≤j→(H j).Refines (H i)) (B : SubformulaFragment)
    (hNames : ∀ a, ∃ i,a∈range (H i).names)
    (hJobs : ∀ n (p : Formula n), p∈B.formulas n → ∀ t, ∃ i,(H i).FormulaSolved p t) :
    (readings H M).Coherent atTop B := by
  have noBoth {n : ℕ} {p : Formula n} {t : Fin n→D}
      (yt : (readings H M).truth atTop p t) (nt : (readings H M).falsehood atTop p t) : False := by
    obtain ⟨_,h,n⟩ := (yt.and nt).exists
    exact n h
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    obtain ⟨i,hi⟩ := hNames a
    obtain ⟨j,hj⟩ := hNames b
    constructor
    · intro h
      obtain ⟨l,hl⟩ := eventually_atTop.mp h
      let q := max (max i j) l
      have hiq : i≤q := (le_max_left i j).trans (le_max_left _ _)
      have hjq : j≤q := (le_max_right i j).trans (le_max_left _ _)
      exact ((M q).readName_eq (named_mono (hH hiq) hi) (named_mono (hH hjq) hj)).mp
        (hl _ (le_max_right _ _))
    · rintro rfl
      exact .of_forall (fun _=>rfl)
  · intro n p hp t
    obtain ⟨i,hi⟩ := hJobs n p hp t
    exact hi.1.elim (fun h=>Or.inl (readings_truth H M hH h))
      (fun h=>Or.inr (readings_truth H M hH h))
  · intro n ps hp t nt
    obtain ⟨i,hi⟩ := hJobs n (.conjunction ps) hp t
    rcases hi.2 with hit|⟨j,hj⟩
    · exact (noBoth (readings_truth H M hH hit) nt).elim
    · exact ⟨j,readings_truth H M hH hj⟩
  · intro n p hp t yt
    obtain ⟨i,hi⟩ := hJobs n (.existsOne p) hp t
    rcases hi.2 with hif|⟨a,ha⟩
    · exact (noBoth yt (readings_truth H M hH hif)).elim
    · exact ⟨a,readings_truth H M hH ha⟩

theorem readings_keeps_stage (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄, i≤j→(H j).Refines (H i)) (B : SubformulaFragment)
    (hc : (readings H M).Coherent atTop B)
    (hLang : ∀ i, (H i).theory ⊆ B.formulas (H i).width) (i : ℕ) :
    theoryRealizes (H i).theory ((readings H M).finalTape atTop) (H i).names :=
  fun p hp => ((readings H M).realize_finalTape_iff_truth atTop B hc p (hLang i hp) _).mpr
    (readings_truth H M hH ((H i).forces_own hp))

/-- A stage may use a different external enumeration of a literal
set of conjuncts. It suffices to carry its exact same-assignment
semantic reading in the selected fragment; no syntax injectivity or
replacement of the actual physical witness is inferred. -/
theorem readings_keeps_stage_of_semantic_read (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄, i≤j→(H j).Refines (H i)) (B : SubformulaFragment)
    (hc : (readings H M).Coherent atTop B)
    (hRead : ∀ i p, p∈(H i).theory → ∃ q∈B.formulas (H i).width,
       ∀ (X : Type u) (I : RelationTape X) t,p.realize I t ↔ q.realize I t)
    (i : ℕ) :
    theoryRealizes (H i).theory ((readings H M).finalTape atTop) (H i).names := by
  intro p hp
  obtain ⟨q,hq,hEq⟩ := hRead i p hp
  let G := readings H M
  have hP : G.truth atTop p (H i).names := readings_truth H M hH ((H i).forces_own hp)
  have hQ : G.truth atTop q (H i).names :=
    hP.mono (fun j hj=>(hEq _ (G.tape j) _).mp hj)
  exact (hEq D (G.finalTape atTop) _).mpr
    ((G.realize_finalTape_iff_truth atTop B hc q hq _).mpr hQ)

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.scheduled_countable
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.readings_coherent
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.readings_keeps_stage
