import MBV.ActualTuple1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}

/-- The valency conclusions obtained from the root calculation. The upper
bound is uniform in the singular. The exact successor value is asserted
where selected failures are cofinal, including at such fixed points. -/
def RootValencies (a : GroundScale κ 0) (s : Set (Index κ)) (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular → Nonempty (Levels ρ) ∧ ∀ l : Levels ρ,
    (∃ J : Type u, #J ≤ succ ρ ∧ NamedValCover l J (⊤ : PosetRO P)) ∧
    (∀ c : PosetRO P, namedValNumber l c ≤ succ ρ) ∧
    (BadCofinal a s ρ →
      NamedValLower P l ∧
      namedValNumber l (⊤ : PosetRO P) = succ ρ ∧
      (∀ c : PosetRO P, c ≠ ⊥ → namedValNumber l c = succ ρ) ∧
      (∀ p : P, valNumber l p = succ ρ) ∧
      globalValNumber (P := P) l = succ ρ) ∧
    (∀ c : PosetRO P, c ≠ ⊥ → namedValNumber l c ≤ ρ →
      ∃ t < ρ, ∀ b, t < b → b < ρ → ExactHosts P b 1)

theorem ProductConclusions.root_valencies {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A S d) (hκ : κ.IsSingular)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    RootValencies A S (ProductOrder d) := by
  intro ρ hr
  refine ⟨levels_exist hr,?_⟩
  intro l
  obtain ⟨_,_,_,_,tail,diag⟩ := pc.singular ρ hr
  have bank := ordinary_bank (A := A) hκ d gch ρ hr.aleph0_le
    (fun i e => hr.not_isRegular (e ▸ A.regular i))
  obtain ⟨J,hJ,hcover⟩ := bank.named_val_upper hr.aleph0_le l
  refine ⟨⟨J,hJ,hcover⟩,?_,?_,?_⟩
  · intro c
    have hit : #J ∈ {k | ∃ M : Type u, #M = k ∧ NamedValCover l M c} :=
      ⟨J,rfl,hcover.restrict le_top⟩
    exact (csInf_le' hit).trans hJ
  · intro bad
    have low := (diag bad).val_lower hr bad l
    have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
      intro e
      obtain ⟨p⟩ := pc.inhabited
      exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
    have actual := named_val_number hr.aleph0_le l bank low
    exact ⟨named_val_lower l low,actual ⊤ full,actual,
      val_number hr.aleph0_le l bank low,global_val_number hr.aleph0_le l bank low pc.inhabited⟩
  · intro c hc small
    apply tail.mp
    intro bad
    have eq := named_val_number hr.aleph0_le l bank ((diag bad).val_lower hr bad l) c hc
    exact (lt_succ ρ).not_ge (eq.symm.trans_le small)

#check named_root_image_decoder
#check NamedValCover.cofinal_tuple
#check Diagonal.val_lower
#print RootValencies
#print axioms RootValencies
#print axioms ProductConclusions.root_valencies
end MixedBV
end
