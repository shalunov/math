import IUPrinted15123ActualFinitePowerDominanceAndMaximalProfileClasses
import IUPrinted15122ActualTotalCommutatorFinitePowerKernelComparisons

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v

noncomputable section

variable {σ : Signature.{v}} {H : Type u} [AlgebraOf σ H]

/-- The exact total/total term condition is computed coordinatewise on
the actual homogeneous algebraic power, with constants included. -/
private theorem termAbelian_actualProfilePower {I : Type u}
    (hAb : TermAbelian σ H) : TermAbelian σ (I → H) := by
  intro m n t x x' y y' he
  funext i
  let ev : Hom σ (I → H) H := ⟨fun a => a i, fun _ _ => rfl⟩
  have read (a : Fin m → (I → H)) (b : Fin n → (I → H)) :
      t.eval (Sum.elim a b) i = t.eval (Sum.elim (fun j => a j i) (fun j => b j i)) :=
    (Term.eval_hom ev t (Sum.elim a b)).trans
      (congrArg (fun q : Fin m ⊕ Fin n → H => t.eval q)
        (funext (fun j => by cases j <;> rfl)))
  have hEq : t.eval (Sum.elim (fun j => x j i) (fun j => y j i)) =
      t.eval (Sum.elim (fun j => x j i) (fun j => y' j i)) :=
    (read x y).symm.trans ((congrFun he i).trans (read x y'))
  have h := hAb t (fun j => x j i) (fun j => x' j i) (fun j => y j i) (fun j => y' j i) hEq
  exact (read x' y).trans (h.trans (read x' y').symm)

private theorem termAbelian_of_actualProfileDeltaTrivial
    (hδ : ∀ a b : H, (Congruence.totalCommutator (σ := σ) (A := H)).Rel a b → a = b) :
    TermAbelian σ H := by
  intro m n t x x' y y' he
  apply hδ
  apply Congruence.totalCommutator_term_condition t x x' y y'
  rw [he]
  exact (Congruence.totalCommutator (σ := σ) (A := H)).refl _

private theorem actualProfileDeltaTrivial_of_termAbelian (hAb : TermAbelian σ H) :
    ∀ a b : H, (Congruence.totalCommutator (σ := σ) (A := H)).Rel a b → a = b := by
  let e : Hom σ H H := ⟨id, fun _ _ => rfl⟩
  have hle := Congruence.totalCommutator_le_of_modAbelian e.ker (e.ker_termAbelianModulo hAb)
  intro a b h
  exact hle h

variable {m : ℕ} (A : Fin m → Type u) [∀ i, AlgebraOf σ (A i)] [∀ i, Finite (A i)]

/-- The existing finite nonempty dominance witness is the actual algebra
embedding used to transport the term condition back to the smaller profile. -/
theorem profileTermAbelian_of_dominance (S U : OrderedProfile (σ:=σ) A)
    (hSU : ProfileDominates (σ:=σ) A S U) (hAb : TermAbelian σ (ProfileProduct (σ:=σ) A U)) :
    TermAbelian σ (ProfileProduct (σ:=σ) A S) := by
  obtain ⟨I, _, _, e, he⟩ := hSU
  have hPower : TermAbelian σ (I → ProfileProduct (σ:=σ) A U) := termAbelian_actualProfilePower hAb
  intro k l t x x' y y' h
  apply he
  exact (e.ker_termAbelianModulo hPower) t x x' y y' (congrArg e.toFun h)

/-- The printed zero-commutator test is unchanged by replacing a profile
with another member of the same actual mutual-dominance class. -/
theorem profileTotalCommutator_trivial_of_mutual_dominance (S U : OrderedProfile (σ:=σ) A)
    (hSU : ProfileDominates (σ:=σ) A S U) (hUS : ProfileDominates (σ:=σ) A U S) :
    (∀ a b : ProfileProduct (σ:=σ) A S,
      (Congruence.totalCommutator (σ := σ) (A := ProfileProduct (σ:=σ) A S)).Rel a b → a = b) ↔
    (∀ a b : ProfileProduct (σ:=σ) A U,
      (Congruence.totalCommutator (σ := σ) (A := ProfileProduct (σ:=σ) A U)).Rel a b → a = b) :=
  ⟨fun h => actualProfileDeltaTrivial_of_termAbelian
      (profileTermAbelian_of_dominance A U S hUS (termAbelian_of_actualProfileDeltaTrivial h)),
    fun h => actualProfileDeltaTrivial_of_termAbelian
      (profileTermAbelian_of_dominance A S U hSU (termAbelian_of_actualProfileDeltaTrivial h))⟩

theorem profileTotalCommutator_trivial_of_class_eq (S U : OrderedProfile (σ:=σ) A)
    (h : profileClass (σ:=σ) A S = profileClass (σ:=σ) A U) :
    (∀ a b : ProfileProduct (σ:=σ) A S,
      (Congruence.totalCommutator (σ := σ) (A := ProfileProduct (σ:=σ) A S)).Rel a b → a = b) ↔
    (∀ a b : ProfileProduct (σ:=σ) A U,
      (Congruence.totalCommutator (σ := σ) (A := ProfileProduct (σ:=σ) A U)).Rel a b → a = b) :=
  profileTotalCommutator_trivial_of_mutual_dominance A S U
    ((profileClass_le_iff (σ:=σ) A S U).mp h.le) ((profileClass_le_iff (σ:=σ) A U S).mp h.symm.le)

#print axioms profileTermAbelian_of_dominance
#print axioms profileTotalCommutator_trivial_of_class_eq

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
