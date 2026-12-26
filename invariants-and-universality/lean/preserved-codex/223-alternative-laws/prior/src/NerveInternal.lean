import NerveRates

/-! Least-Supports.tex, ls:cor:rnerve, lines 301–337.
This is a relative theorem. The model probability and singleton decomposition
inputs appear explicitly. There is no ambient determinacy assumption. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open scoped Classical
open MeasureTheory

variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}
variable {S : J → Finset I}

theorem mass_mono_full (Z : TransitiveZF M) {p q : R M → Prop}
    (e : Full fun x => p x → q x) : mass p ≤ mass q := by
  obtain ⟨c,hc,n,r⟩ := e
  apply le_sInf
  rintro t ⟨d,hd,u,rfl⟩
  have h : ∀ x : R M, p x → x.val ∈ (bothCodes c d).denote := by
    intro x hx
    rw [both_denote]
    by_cases w : x.val ∈ c.denote
    · exact .inl w
    · exact .inr (u _ (r x w hx))
  have le : mass p ≤ fairHaar (bothCodes c d).denote := sInf_le ⟨bothCodes c d,both_inside Z hc hd,h,rfl⟩
  apply le.trans
  rw [both_denote]
  exact (measure_union_le _ _).trans (by rw [n,zero_add])

theorem mass_congr_full (Z : TransitiveZF M) {p q : R M → Prop}
    (e : Full fun x => p x ↔ q x) : mass p = mass q :=
  le_antisymm (mass_mono_full Z (e.mono fun _ k => k.mp))
    (mass_mono_full Z (e.mono fun _ k => k.mpr))

theorem joint_representative_rates (H : InternalProbability Z) (r : Representatives a F)
    (h : JointLaw a F) (b : U) (hb : b ∈ M) :
    (mass fun x => (vector a F x).val ∈ b) =
      mass fun z => vec K (fun j => deg M (r.pick j (fresh K j z)).val) ∈ b := by
  rw [h b hb]
  apply mass_congr_full Z
  exact (fresh_representatives H r).mono fun _ e =>
    iff_of_eq (congrArg (fun v => v ∈ b) (congrArg (vec K) (funext e)).symm)

/-- Simultaneous criterion, with a witness ranging over actual model degrees
and each Cset defined by strictly positive numerical fair probability. -/
theorem common_lower_criterion (Q : FairRules Z) (B : BorelAccuracy Z)
    (sup : Supports a F S) :
    Full fun x => ∀ u : Finset J, u.Nonempty →
      ((∃ i, ∀ j ∈ u, i ∈ S j) ↔
       ∃ d ∈ M, IsDeg M d ∧ (∀ j ∈ u, degreeLE M d (out a F j x)) ∧
         ¬ ∀ j ∈ u, 0 < mass (fun y => degreeLE M d (out a F j y))) := by
  apply (simultaneous Q sup).mono
  intro x hx u hu
  apply (hx u hu).trans
  unfold Witness
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hd
  apply and_congr_right
  intro _
  apply not_congr
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  obtain ⟨r,rfl⟩ := hd
  simp only [constantLower,degreeLE_deg]
  exact positive_iff B Q (test (observe a F j) (x:=id) (d:=fun _ => r)
    (V.self (Re Z)) (V.const r.property)) (fun x y e => by
      rw [tail_out a F j (x:=x) (y:=y) e])

/-- Conditional assembly in one transitive model. The three antecedents
are separate open interfaces. The target does not ask for witnesses on
a larger externally chosen universe of tapes or events. -/
theorem internal_common_lower_of_inputs
    (M : U) (Z : TransitiveZF M) (ad : AD M)
    (measure_transfer : AD M → InternalProbability Z)
    (regularity_transfer : AD M → BorelAccuracy Z)
    (singleton_transfer : AD M → Singletons Z)
    {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}
    (a : Base L) (F : Family L K) :
    ∃ S : J → Finset I, Supports a F S ∧
      (Full fun x => ∀ u : Finset J, u.Nonempty →
        ((∃ i, ∀ j ∈ u, i ∈ S j) ↔
          ∃ d ∈ M, IsDeg M d ∧ (∀ j ∈ u, degreeLE M d (out a F j x)) ∧
            ¬ ∀ j ∈ u, 0 < mass (fun y => degreeLE M d (out a F j y)))) ∧
      (∀ {I' : Type} {L' : ListIndex Z I'} (a' : Base L') (F' : Family L' K)
          (T : J → Finset I'), Supports a' F' T → distribution a F = distribution a' F' →
          ∀ u : Finset J, u.Nonempty → (Hit S u ↔ Hit T u)) ∧
      (∀ j k, PairLaw a F j k ↔ Disjoint (S j) (S k)) ∧
      (Pairwise (PairLaw a F) → JointLaw a F) ∧
      (Pairwise (PairLaw a F) → ∀ r : Representatives a F, ∀ b ∈ M,
        (mass fun x => (vector a F x).val ∈ b) =
          mass fun z => vec K (fun j => deg M (r.pick j (fresh K j z)).val) ∈ b) := by
  have H := measure_transfer ad
  have B := regularity_transfer ad
  obtain ⟨S,sup⟩ := supports_of_singletons H.rules (singleton_transfer ad a F)
  have joint (h : Pairwise (PairLaw a F)) : JointLaw a F :=
    (joint_rate H B a F).mpr (pairwise_joint H.rules H.bits sup
      fun j k w => (pair_rate H B a F j k).mp (h w))
  refine ⟨S,sup,common_lower_criterion H.rules B sup,?_,?_,joint,?_⟩
  · intro I' L' a' F' T t e
    exact same_nerve H.rules sup t (distribution_law H B e)
  · exact fun j k => (pair_rate H B a F j k).trans (pair_iff H.rules sup j k)
  · exact fun h r => joint_representative_rates H r (joint h)

end IU223
