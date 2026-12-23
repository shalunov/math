module
public import SuccessiveRootsExtendHomExact
public import SuccessiveRootsExtendFormExact

@[expose] public section
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
noncomputable section

/-- uni:root, Lemma 16.2.5 of Invariants and Universality.
    The same actual standard Borel group H(S) is used in both conclusions. -/
theorem successive_roots (S : Type) [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x))
    (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) :
    StandardBorelSpace (H S) ∧ Measurable (fun x : H S × H S => x.1 + x.2) ∧
      Measurable (fun x : H S => -x) ∧ MeasurableEmbedding (baseEmbed S : S → H S) ∧
      (∀ (A : Type) [AddCommGroup A], Cardinal.mk A ≤ Cardinal.continuum →
        ∀ g : torsionPart A →+ S, ∃ f : A →+ H S, ∀ a : torsionPart A,
          f a.val = baseEmbed S (g a)) ∧
      (∀ (j s : ℕ), 0 < j → ∀ b : Table S j (Values s), Recorded (fun a => b a) →
        ∃ f : Table (H S) j (Values s), Nonempty (Recorded (fun a => f a)) ∧
          ∀ x : Fin j → S, f (fun i => baseEmbed S (x i)) = b x) := by
  let : StandardBorelSpace (H S) := h_standardBorel ha hn
  exact ⟨‹StandardBorelSpace (H S)›,hAdd_measurable ha hn,hNeg_measurable ha hn,
    (baseEmbed_measurable ha hn).measurableEmbedding (baseEmbed_injective S),
    fun A _ hA => successive_roots_extend_hom (A:=A) hS hA,
    fun _ _ hj b r => successive_roots_extend_form ha hn hS b r hj⟩

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.successive_roots
