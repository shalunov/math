import IUGregoryBorelActualDirectParser
import IUGregoryRawOmegaProperTablesOnly
import IUGregoryBorelRawNativeAxioms

open Set Function MeasureTheory
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment
open RawBorelTest

/-- Countable-selector read on all candidate numerical maps.
On every accepted standard map it equals the exact literal tape.
Its values off the standardness locus are not used. -/
def BorelCandidateAddressTape (nums : ℕ→ℕ) (R : RelationTape ℕ) : RelationTape ℕ :=
  fun k l t=>∃ j,nums j=l ∧ actualEqualityTape R k j t

theorem candidate_address_tape_eq (nums : ℕ→ℕ) (hinj : Injective nums) (R : RelationTape ℕ) :
    BorelCandidateAddressTape nums R=addressEqualityTape nums R := by
  funext k l t
  apply propext
  by_cases h : ∃ j,nums j=l
  · unfold BorelCandidateAddressTape addressEqualityTape
    rw [dite_eq_left h]
    exact ⟨fun ⟨j,hj,hj'⟩=>hinj (hj.trans h.choose_spec.symm) ▸ hj',
      fun ht=>⟨h.choose,h.choose_spec,ht⟩⟩
  · unfold BorelCandidateAddressTape addressEqualityTape
    rw [dite_eq_right h]
    exact ⟨fun ⟨j,e,_⟩=>h ⟨j,e⟩,False.elim⟩

theorem RawBorelTest.measurable_prop_read {Z : Type u} [MeasurableSpace Z] {P : Z→Prop}
    (h : RawBorelTest P) : Measurable P := by
  intro s _
  by_cases ht : (True : Prop)∈s <;> by_cases hf : (False : Prop)∈s
  · have e : P ⁻¹' s=univ := by
      ext z
      by_cases p : P z
      · rw [mem_preimage,show P z=True from propext (iff_true_intro p)]
        exact ⟨fun _=>mem_univ z,fun _=>ht⟩
      · rw [mem_preimage,show P z=False from propext (iff_false_intro p)]
        exact ⟨fun _=>mem_univ z,fun _=>hf⟩
    rw [e]
    exact MeasurableSet.univ
  · have e : P ⁻¹' s={z | P z} := by
      ext z
      by_cases p : P z
      · rw [mem_preimage,show P z=True from propext (iff_true_intro p)]
        exact ⟨fun _=>p,fun _=>ht⟩
      · rw [mem_preimage,show P z=False from propext (iff_false_intro p)]
        exact ⟨fun h'=>False.elim (hf h'),fun h'=>False.elim (p h')⟩
    exact e.symm ▸ h
  · have e : P ⁻¹' s=({z | P z})ᶜ := by
      ext z
      by_cases p : P z
      · rw [mem_preimage,show P z=True from propext (iff_true_intro p)]
        exact ⟨fun h'=>False.elim (ht h'),fun h'=>False.elim (h' p)⟩
      · rw [mem_preimage,show P z=False from propext (iff_false_intro p)]
        exact ⟨fun _=>p,fun _=>hf⟩
    exact e.symm ▸ h.compl
  · have e : P ⁻¹' s=∅ := by
      ext z
      by_cases p : P z
      · rw [mem_preimage,show P z=True from propext (iff_true_intro p)]
        exact ⟨fun h'=>False.elim (ht h'),fun h'=>False.elim h'⟩
      · rw [mem_preimage,show P z=False from propext (iff_false_intro p)]
        exact ⟨fun h'=>False.elim (hf h'),fun h'=>False.elim h'⟩
    exact e.symm ▸ MeasurableSet.empty

theorem candidate_address_tape_measurable {Z : Type u} [MeasurableSpace Z]
    (nums : Z→ℕ→ℕ) (R : Z→RelationTape ℕ)
    (hN : ∀ j,Measurable (fun z=>nums z j))
    (hR : ∀ k l t,Measurable (fun z=>R z k l t))
    (k l : ℕ) (t : Fin k→ℕ) :
    Measurable (fun z=>BorelCandidateAddressTape (nums z) (R z) k l t) := by
  apply RawBorelTest.measurable_prop_read
  apply existsTest
  intro j
  refine conjunction (numericEq (fun z=>nums z j) (fun _=>l) (hN j) measurable_const) ?_
  cases j with
  | zero => exact constTest (actualEqualityTape (fun k _ _=>False : RelationTape ℕ) k 0 t)
  | succ j => exact (hR k j t).setOf

/-- This is the decidable-coordinate condition for the actual
existing candidate tables, with no well-foundedness requirement. -/
def RawOmegaTableChecks (C : RawOmegaRankCode) (root : ℕ) (B : RawBank)
    (L U : RelationTape ℕ) (T V : RawTruth) (f : ℕ→ℕ) : Prop :=
  B.ValidDirectParser C.mem C.nums (C.nums 0) (C.nums 1) (C.nums 2) (C.nums 3) ∧
  Injective f ∧ ¬Surjective f ∧
  B.validTruth (addressEqualityTape C.nums L) T ∧ B.validTruth (addressEqualityTape C.nums U) V ∧
  T.agrees V f ∧ T 0 (root+4) Fin.elim0=true

theorem RawOmegaProperTables.checks {C : RawOmegaRankCode} {root : ℕ}
    (T : RawOmegaProperTables C root) :
    RawOmegaTableChecks C root T.parser T.lower T.upper T.lowerTruth T.upperTruth T.old :=
  ⟨T.validParser,T.injectiveOld,T.properOld,T.validLower,T.validUpper,T.agreement,T.top⟩

theorem rawOmegaNative_and_table_checks_borel {Z : Type u} [MeasurableSpace Z]
    (C : Z→RawOmegaRankCode) (hC : RawOmegaRankCode.CoordinateRead C)
    (root : Z→ℕ) (hr : Measurable root)
    (B : Z→RawBank) (hB : ∀ n i,Measurable (fun z=>(B z).inst n i))
    (hc : ∀ n i j,Measurable (fun z=>(B z).conjunct n i j))
    (L U : Z→RelationTape ℕ) (T V : Z→RawTruth) (f : Z→ℕ→ℕ)
    (hL : ∀ k l t,Measurable (fun z=>L z k l t)) (hU : ∀ k l t,Measurable (fun z=>U z k l t))
    (hT : ∀ k l t,Measurable (fun z=>T z k l t)) (hV : ∀ k l t,Measurable (fun z=>V z k l t))
    (hf : ∀ k,Measurable (fun z=>f z k)) :
    RawBorelTest (fun z=>(C z).ExactNativeAxioms ∧
      RawOmegaTableChecks (C z) (root z) (B z) (L z) (U z) (T z) (V z) (f z)) := by
  have state := RawOmegaRankCode.borel_exact_native_axioms C hC
  have parser := RawBank.validDirectParser_borel (fun z=>(C z).mem) (fun z=>(C z).nums) B hC.mem hC.nums hB hc
  have pinj : RawBorelTest (fun z=>Injective (f z)) :=
    allTest (fun i=>allTest (fun j=>impliesTest (numericEq (fun z=>f z i) (fun z=>f z j) (hf i) (hf j))
      (constTest (i=j))))
  have prop : RawBorelTest (fun z=>¬Surjective (f z)) :=
    negate (allTest (fun j=>existsTest (fun i=>numericEq (fun z=>f z i) (fun _=>j) (hf i) measurable_const)))
  have hreadL := RawBank.validTruth_borel (D:=B) (T:=T)
    (R:=fun z=>BorelCandidateAddressTape (C z).nums (L z)) hB hc
    (candidate_address_tape_measurable (fun z=>(C z).nums) L hC.nums hL)
    (fun n i t=>(hT n i t).eq measurable_const)
  have hreadU := RawBank.validTruth_borel (D:=B) (T:=V)
    (R:=fun z=>BorelCandidateAddressTape (C z).nums (U z)) hB hc
    (candidate_address_tape_measurable (fun z=>(C z).nums) U hC.nums hU)
    (fun n i t=>(hV n i t).eq measurable_const)
  have agree := RawTruth.agrees_borel hT hV hf
  have top : RawBorelTest (fun z=>T z 0 (root z+4) Fin.elim0=true) := by
    refine (existsTest (fun r=>conjunction (numericEq root (fun _=>r) hr measurable_const)
      ((measurableSet_singleton true).preimage (hT 0 (r+4) Fin.elim0)))).of_pointwise ?_
    intro z
    exact ⟨by rintro ⟨r,e,h⟩; rw [e]; exact h,fun h=>⟨root z,rfl,h⟩⟩
  refine (conjunction state (conjunction parser (conjunction pinj (conjunction prop
    (conjunction hreadL (conjunction hreadU (conjunction agree top))))))).of_pointwise ?_
  intro z
  constructor
  · rintro ⟨hc0,hP,hi,hn,hL',hU',hAg,htop⟩
    rw [candidate_address_tape_eq _ hc0.1.nat_injective] at hL' hU'
    exact ⟨hc0,hP,hi,hn,hL',hU',hAg,htop⟩
  · rintro ⟨hc0,hP,hi,hn,hL',hU',hAg,htop⟩
    rw [←candidate_address_tape_eq _ hc0.1.nat_injective] at hL' hU'
    exact ⟨hc0,hP,hi,hn,hL',hU',hAg,htop⟩

end InvariantsUniversality.GregoryFragment
