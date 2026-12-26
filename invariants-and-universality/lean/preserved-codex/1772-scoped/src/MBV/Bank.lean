import MBV.Factors


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

def Bank (P : Type u) [Preorder P] (κ θ : Cardinal.{u}) : Prop :=
  ∃ T : Set (DeltaCount.Stage κ → PosetRO P), #T ≤ θ ∧
    ∀ (f : DeltaCount.Stage κ → PosetRO P) (p : P), ∃ q ≤ p, ∃ g ∈ T,
      ∀ x, condition q ⊓ f x = condition q ⊓ g x

theorem bank_of_card {P : Type u} [Preorder P] {κ θ : Cardinal.{u}}
    (h : #(DeltaCount.Stage κ → PosetRO P) ≤ θ) : Bank P κ θ :=
  ⟨Set.univ,Cardinal.mk_univ.trans_le h,fun f p => ⟨p,le_rfl,f,mem_univ _,fun _ => rfl⟩⟩

namespace Bank

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The full cylinder over a regular open head truth is regular open. -/
def cylinder (b : PosetRO P) : PosetRO (P × Q) :=
  ⟨⟨{p | p.1 ∈ roSet b},fun _ _ h h' => b.val.lower h.1 h'⟩,by
    ext p
    apply (lower_mem_double _ _).trans
    change regularize (fun r : P × Q => r.1 ∈ roSet b) p ↔ p.1 ∈ roSet b
    constructor
    · intro h
      apply (regularize_roSet b p.1).1
      intro a ha
      obtain ⟨s,hs,he⟩ := h (a,p.2) ⟨ha,le_rfl⟩
      exact ⟨s.1,hs.1,he⟩
    · exact fun h r hr => ⟨r,le_rfl,b.val.lower hr.1 h⟩⟩

theorem local_eq (p : P) (b c : PosetRO P)
    (h : ∀ r ≤ p, r ∈ roSet b ↔ r ∈ roSet c) : condition p ⊓ b = condition p ⊓ c := by
  apply le_antisymm <;> apply le_of_positive_dense <;> intro r hr <;>
    obtain ⟨hr₁,hr₂⟩ := (roSet_inf _ _ _).1 hr <;>
    obtain ⟨s,hs,hsp⟩ := (lower_mem_double (principalDown P p) r).1 hr₁ r le_rfl <;>
    refine ⟨s,hs,(roSet_inf _ _ _).2 ⟨(condition p).val.lower hs hr₁,?_⟩⟩
  · exact (h s hsp).1 (b.val.lower hs hr₂)
  · exact (h s hsp).2 (c.val.lower hs hr₂)

end Bank


end MixedBV
end
