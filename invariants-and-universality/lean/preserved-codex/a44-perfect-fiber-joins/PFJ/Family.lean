import PFJ.Meets
import PFJ.Marginal

/-! One cone for all arities, all upper bases and both conull sets.
The cone pays for countably many codes of continuous operations. -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ.Tree

def Local (a : Degree) (k m : ℕ) (S T : Finset (Fin m)) : Prop :=
  (S.Nonempty → ∀ q, a ≼ q → ∀ β : Cantor, (actualDegree β ≼ q ∨ S.card < k) →
    ∀ A : Set Degree, ConullAt q A →
      ∀ᵐ t ∂joint (prob k β) m, face q (S.image (branch (raw t.1) ∘ t.2)) ∈ A) ∧
  (k ≤ S.card → ∀ β : Cantor, ∀ w : Labels k β, ∀ z : Fin m → Cantor,
    Injective z → actualDegree β ≼ face a (S.image (branch (raw w) ∘ z))) ∧
  (∀ q p, a ≼ q → a ≼ p → ∀ β : Cantor, (rep q = β ∨ S.card < k) →
    ∀ z : Fin m → Cantor, Injective z → ∀ᵐ w ∂prob k β,
      LowerTest q p S T (branch (raw w) ∘ z) z)

theorem all_local : ∀ᶠ a in high, ∀ k, 2 ≤ k → ∀ m, ∀ S T : Finset (Fin m), Local a k m S T := by
  refine eventually_countable_forall.mpr fun k => eventually_countable_forall.mpr fun hk =>
    eventually_countable_forall.mpr fun m => eventually_countable_forall.mpr fun S =>
      eventually_countable_forall.mpr fun T => ?_
  let : NeZero k := ⟨by omega⟩
  simp only [Local,eventually_and]
  exact ⟨eventually_countable_forall.mpr (good_marginal hk S),
    eventually_countable_forall.mpr (coding S),fixed_addresses k S T⟩

theorem family_high : OnCone fun a => ∀ b, a ≼ b → ∀ k : ℕ, 2 ≤ k →
    ∀ A B : Set Degree, ConullAt a A → ConullAt b B → ∃ P, Pattern a b k A B P := by
  apply high_iff.mp
  filter_upwards [all_local] with a ha
  intro b hab k hk A B hA hB
  let : NeZero k := ⟨by omega⟩
  let β := rep b
  let X := fun w : Labels k β => branch (raw w)
  have hβ : actualDegree β = b := deg_rep b
  have hm : Measurable (uncurry X) := joint_measurable
  have hx : ∀ w z, actualDegree z ≼ actualDegree (X w z) := fun w => branch_address (raw w)
  refine extractFour (prob k β) X (fun _ => branch_fixed _) (fun _ => branch_inj _) hm ?_ ?_ ?_ ?_
  · intro m _ S hS hsk
    exact (ha k hk m S S).1 hS a (Below.refl _) β (.inr hsk) A hA
  · intro m _ S hS
    exact (ha k hk m S S).1 hS b hab β (.inl (by rw [hβ]; exact Below.refl _)) B hB
  · intro m _ S hS
    filter_upwards [ae_injective_addresses (prob k β) m] with t ht
    have h := (ha k hk m S S).2.1 hS β t.1 t.2 ht
    rw [hβ] at h
    exact h
  · intro m _
    refine meet_transfer_flags (prob k β) X hm hx hab (k := k) ?_
    intro S T e f _ he _
    apply (ha k hk m S T).2.2 _ _ (flag_low hab e) (flag_low hab f) β
    exact he.imp_left (fun h => by rw [h]; rfl)

end PFJ.Tree
