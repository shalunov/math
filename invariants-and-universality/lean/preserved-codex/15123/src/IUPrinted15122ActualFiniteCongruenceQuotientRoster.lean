import IUPrinted15122ActualCongruenceQuotientAlgebraAndAbelianTarget
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

namespace InvariantsUniversality.ResidualDetector

universe u v

variable {σ : Signature.{v}} {A D : Type u} [AlgebraOf σ A]

namespace Congruence

private def equalityForSeparation : Congruence σ A where
  Rel := Eq
  refl _ := rfl
  symm h := h.symm
  trans h k := h.trans k
  compatible o _ _ h := congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext h)

instance finiteCarrierCongruences [Finite A] : Finite (Congruence σ A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let code : Congruence σ A → (A → A → Bool) :=
    fun c a b => decide (c.Rel a b)
  apply Finite.of_injective code
  intro c e h
  apply Congruence.extensional
  intro a b
  have hval : decide (c.Rel a b) = decide (e.Rel a b) :=
    congrArg (fun f : A → A → Bool => f a b) h
  exact decide_eq_decide.mp hval

private theorem hasSeparatingQuotientSize (a b : A) (hab : a ≠ b) :
    ∃ n : ℕ, ∃ c : Congruence σ A,
      ¬ c.Rel a b ∧ Nat.card (Quotient c.coordinateSetoid) = n :=
  ⟨_, equalityForSeparation, hab, rfl⟩

/-- The least cardinality of an actual congruence quotient separating
the given pair. On the finite carrier all these quotients are finite. -/
noncomputable def leastSeparatingSize (a b : A) (hab : a ≠ b) : ℕ := by
  classical
  exact Nat.find (hasSeparatingQuotientSize (σ := σ) a b hab)

theorem leastSeparatingSize_attained (a b : A) (hab : a ≠ b) :
    ∃ c : Congruence σ A,
      ¬ c.Rel a b ∧ Nat.card (Quotient c.coordinateSetoid) =
        leastSeparatingSize (σ := σ) a b hab := by
  classical
  exact Nat.find_spec (hasSeparatingQuotientSize (σ := σ) a b hab)

theorem leastSeparatingSize_le (a b : A) (hab : a ≠ b)
    (c : Congruence σ A) (hc : ¬ c.Rel a b) :
    leastSeparatingSize (σ := σ) a b hab ≤ Nat.card (Quotient c.coordinateSetoid) := by
  classical
  exact Nat.find_min' (hasSeparatingQuotientSize (σ := σ) a b hab) ⟨c,hc,rfl⟩

end Congruence

/-- All and only the genuinely small congruence quotients, one index
per congruence. No independence or separating property is a premise. -/
abbrev SmallCongruenceQuotient (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] (m : ℕ) :=
  {c : Congruence σ A // Nat.card (Quotient c.coordinateSetoid) ≤ m}

structure ActualFiniteCongruenceRoster (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] where
  z : A
  w : A
  hChosenRelation : (Congruence.totalCommutator (σ := σ) (A := A)).Rel z w
  hChosenDistinct : z ≠ w
  bound : ℕ
  hMin : ∀ c : Congruence σ A, ¬ c.Rel z w → bound ≤ Nat.card (Quotient c.coordinateSetoid)
  hAttained : ∃ c : Congruence σ A, ¬ c.Rel z w ∧ Nat.card (Quotient c.coordinateSetoid) = bound
  hMax : ∀ (a b : A), (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b →
    ∀ hab : a ≠ b, Congruence.leastSeparatingSize (σ := σ) a b hab ≤ bound
  hSeparates : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a ≠ b →
    ∃ i : SmallCongruenceQuotient σ A bound, i.val.quotientHom.toFun a ≠ i.val.quotientHom.toFun b

private abbrev ActualCommutatorPairs (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] :=
  {p : A × A // (Congruence.totalCommutator (σ := σ) (A := A)).Rel p.1 p.2 ∧ p.1 ≠ p.2}

/-- The genuine finite maximization over δ-distinct pairs in the original
algebra. Every δ-distinct pair is read by one of the true small quotients. -/
theorem actual_finite_congruence_roster_exists [Finite A]
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b) :
    Nonempty (ActualFiniteCongruenceRoster σ A) := by
  classical
  obtain ⟨a,b,hab,hne⟩ := hδ
  let p : ActualCommutatorPairs σ A := ⟨(a,b),hab,hne⟩
  let _ : Fintype (ActualCommutatorPairs σ A) := Fintype.ofFinite _
  let size : ActualCommutatorPairs σ A → ℕ := fun q =>
    Congruence.leastSeparatingSize (σ := σ) q.val.1 q.val.2 q.property.2
  obtain ⟨q,_,hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ActualCommutatorPairs σ A)) size
      ⟨p,Finset.mem_univ p⟩
  have hdom (x y : A) (hxy : (Congruence.totalCommutator (σ := σ) (A := A)).Rel x y)
      (hd : x ≠ y) : Congruence.leastSeparatingSize (σ := σ) x y hd ≤ size q := by
    let r : ActualCommutatorPairs σ A := ⟨(x,y),hxy,hd⟩
    exact hmax r (Finset.mem_univ r)
  refine ⟨{
    z := q.val.1
    w := q.val.2
    hChosenRelation := q.property.1
    hChosenDistinct := q.property.2
    bound := size q
    hMin := fun c hc => Congruence.leastSeparatingSize_le _ _ q.property.2 c hc
    hAttained := Congruence.leastSeparatingSize_attained (σ := σ) _ _ q.property.2
    hMax := hdom
    hSeparates := ?_ }⟩
  intro x y hxy hd
  obtain ⟨c,hc,he⟩ := Congruence.leastSeparatingSize_attained (σ := σ) x y hd
  let i : SmallCongruenceQuotient σ A (size q) := ⟨c,he.trans_le (hdom x y hxy hd)⟩
  exact ⟨i,fun eq => hc ((Congruence.quotientHom_eq_iff c x y).1 eq)⟩

noncomputable def actual_finite_congruence_roster [Finite A]
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b) :
    ActualFiniteCongruenceRoster σ A :=
  Classical.choice (actual_finite_congruence_roster_exists hδ)

namespace ActualFiniteCongruenceRoster

abbrev Index (R : ActualFiniteCongruenceRoster σ A) :=
  SmallCongruenceQuotient σ A R.bound

abbrev Target (R : ActualFiniteCongruenceRoster σ A) (i : R.Index) :=
  Quotient i.val.coordinateSetoid

noncomputable def projection (R : ActualFiniteCongruenceRoster σ A) (i : R.Index) :
    Hom σ A (R.Target i) :=
  i.val.quotientHom

theorem projection_surjective (R : ActualFiniteCongruenceRoster σ A) (i : R.Index) :
    Function.Surjective (R.projection i).toFun :=
  i.val.quotientHom_surjective

theorem has_index (R : ActualFiniteCongruenceRoster σ A) : Nonempty R.Index := by
  obtain ⟨i,_⟩ := R.hSeparates R.z R.w R.hChosenRelation R.hChosenDistinct
  exact ⟨i⟩

theorem index_card_pos [Finite A] (R : ActualFiniteCongruenceRoster σ A) :
    0 < Nat.card R.Index := by
  let _ : Nonempty R.Index := R.has_index
  exact Nat.card_pos

variable [AlgebraOf σ D]

/-- The literal original minimal-quotient comparison at a selected
roster index, for a slice of the very same product homomorphism. -/
theorem selected_slice_surjective [Finite A] [IsModularLattice (Congruence σ (A × D))]
    (R : ActualFiniteCongruenceRoster σ A) (i : R.Index)
    (h : Hom σ (A × D) (R.Target i)) (d : D)
    (hsep : h.toFun (R.z,d) ≠ h.toFun (R.w,d)) :
    Function.Surjective (fun a : A => h.toFun (a,d)) :=
  h.actual_coordinate_slice_surjective_of_minimal_quotient R.z R.w d hsep
    (fun c hc => i.property.trans (R.hMin c hc))

end ActualFiniteCongruenceRoster
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_finite_congruence_roster_exists
#print axioms InvariantsUniversality.ResidualDetector.ActualFiniteCongruenceRoster.index_card_pos
#print axioms InvariantsUniversality.ResidualDetector.ActualFiniteCongruenceRoster.selected_slice_surjective
