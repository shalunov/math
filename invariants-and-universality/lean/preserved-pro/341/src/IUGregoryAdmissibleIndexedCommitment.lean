import IUGregoryAdmissibleWitnessCommitment

open Set Function
open scoped Classical
universe u w w' w''

namespace InvariantsUniversality.GregoryFragment

def Formula.gOr {n : ℕ} (p q : Formula n) : Formula n := (p.neg.gAnd q.neg).neg

theorem Formula.realize_gOr {D : Type u} (R : RelationTape D) {n : ℕ}
    (p q : Formula n) (t : Fin n → D) :
    (p.gOr q).realize R t ↔ p.realize R t ∨ q.realize R t := by
  simp only [Formula.gOr,Formula.realize,Formula.realize_gAnd]
  tauto

/-- Deciding a formula and its negation cannot destroy both candidate
commitments: the two rejected base consequences would give a rejected
base disjunction of the original commitment. -/
theorem acceptable_decides
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (ψ : Formula n)
    (t : Fin n → D) (haccept : AcceptableCommitment P red R Γ t)
    (hOr : ∀ {p q}, p ∈ P.formulas n → q ∈ P.formulas n → p.gOr q ∈ P.formulas n) :
    AcceptableCommitment P red R (insert ψ Γ) t ∨
      AcceptableCommitment P red R (insert ψ.neg Γ) t := by
  by_contra h
  unfold AcceptableCommitment at h
  push Not at h
  obtain ⟨⟨p,hp,hpCons,hpN⟩,⟨q,hq,hqCons,hqN⟩⟩ := h
  have c : BaseConsequence red Γ (p.gOr q) := by
    intro E S s hS
    apply (p.realize_gOr _ q s).mpr
    by_cases hψ : ψ.realize S s
    · exact Or.inl (hpCons E S s (fun φ hφ =>
        (Set.mem_insert_iff.mp hφ).elim (fun e => e.symm ▸ hψ) (hS φ)))
    · exact Or.inr (hqCons E S s (fun φ hφ =>
        (Set.mem_insert_iff.mp hφ).elim (fun e => e.symm ▸ hψ) (hS φ)))
  exact (p.realize_gOr R q t).mp (haccept _ (hOr hp hq) c) |>.elim hpN hqN

def theoryWithFreshType {n : ℕ} (Γ : Set (Formula n)) (Δ : Set (Formula (n+1))) :
    Set (Formula (n+1)) :=
  Δ ∪ (fun p : Formula n => p.renameSlots Fin.castSucc) '' Γ

theorem theoryWithFreshType_realizes {D : Type u} {n : ℕ} {Γ : Set (Formula n)}
    {Δ : Set (Formula (n+1))} {R : RelationTape D} {t : Fin n → D} {a : D} :
    theoryRealizes (theoryWithFreshType Γ Δ) R (Fin.snoc t a) ↔
      theoryRealizes Γ R t ∧ theoryRealizes Δ R (Fin.snoc t a) := by
  have e : Fin.snoc t a ∘ Fin.castSucc = t := by
    funext a
    simp [Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun p hp => ?_,fun p hp => h p (Or.inl hp)⟩
    exact e ▸ (p.realize_renameSlots R _ _).mp (h _ (Or.inr ⟨p,hp,rfl⟩))
  · rintro ⟨h,hΔ⟩ p (hp|⟨q,hq,rfl⟩)
    · exact hΔ p hp
    · exact (q.realize_renameSlots R _ _).mpr (e.symm ▸ h q hq)

/-- The simultaneous seed-or-reject step for the second saturation clause.
An admissible collection theorem is needed to supply hReflect: it names
one *actual* small subbank of the new formulas from the selected small
bank of base consequences, not a separate subbank for each index. -/
theorem indexed_commitment_or_reflected_local_failure
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (t : Fin n → D)
    {J : Type w} {C : Type w'} {K : Type w''}
    (Q : UniformSaturationTest P n J C)
    (target : J → Set (Formula (n+1))) (localCuts : K → J → Set (Formula (n+1)))
    (hsat : Q.holds R)
    (hTypes : ∀ j p, p ∈ Q.types j ↔
      p ∈ P.formulas (n+1) ∧ BaseConsequence red (theoryWithFreshType Γ (target j)) p)
    (hReflect : ∀ c, ∃ k, ∀ j p, p ∈ Q.slices c j →
      BaseConsequence red (theoryWithFreshType Γ (localCuts k j)) p) :
    (∃ j a, AcceptableCommitment P red R (theoryWithFreshType Γ (target j)) (Fin.snoc t a)) ∨
    ∃ k, ∀ S : RelationTape D, red D S = R → theoryRealizes Γ S t →
      ¬ ∃ j a, theoryRealizes (localCuts k j) S (Fin.snoc t a) := by
  by_cases hb : ∀ c, ∃ j a, ∀ p ∈ Q.slices c j, p.realize R (Fin.snoc t a)
  · obtain ⟨j,a,hja⟩ := hsat t hb
    exact Or.inl ⟨j,a,fun p hp hc => hja p ((hTypes j p).mpr ⟨hp,hc⟩)⟩
  · push Not at hb
    obtain ⟨c,hc⟩ := hb
    obtain ⟨k,hk⟩ := hReflect c
    refine Or.inr ⟨k,fun S heq hΓ ⟨j,a,hja⟩ => ?_⟩
    obtain ⟨p,hp,hNot⟩ := hc j a
    apply hNot
    rw [← heq]
    exact hk j p hp D S _ (theoryWithFreshType_realizes.mpr ⟨hΓ,hja⟩)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.acceptable_decides
#print axioms InvariantsUniversality.GregoryFragment.indexed_commitment_or_reflected_local_failure
