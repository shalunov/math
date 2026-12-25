import IUGregorySaturationElementaryUnion

open Set Function
open scoped Classical
universe u w

namespace InvariantsUniversality.GregoryFragment

def Formula.renameSlots : {n : ℕ} → Formula n → {m : ℕ} → (Fin n → Fin m) → Formula m
  | _, .equal a b, _, f => .equal (f a) (f b)
  | _, .relation l t, _, f => .relation l (f ∘ t)
  | _, .neg p, _, f => (p.renameSlots f).neg
  | _, .conjunction ps, _, f => .conjunction (fun j => (ps j).renameSlots f)
  | _, .existsOne p, m, f => (p.renameSlots (Fin.snoc (Fin.castSucc ∘ f) (Fin.last m))).existsOne

theorem Formula.realize_renameSlots {D : Type u} (R : RelationTape D)
    {n : ℕ} (p : Formula n) {m : ℕ} (f : Fin n → Fin m) (t : Fin m → D) :
    (p.renameSlots f).realize R t ↔ p.realize R (t ∘ f) := by
  induction p generalizing m with
  | equal a b => rfl
  | relation l q => rfl
  | neg p ih => exact not_congr (ih f t)
  | conjunction ps ih => exact forall_congr' (fun j => ih j f t)
  | existsOne p ih =>
    change (∃ a, (p.renameSlots _).realize R (Fin.snoc t a)) ↔
      ∃ a, p.realize R (Fin.snoc (t ∘ f) a)
    apply exists_congr
    intro a
    have e : Fin.snoc t a ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last m) =
        Fin.snoc (t ∘ f) a := by
      funext b
      refine Fin.lastCases ?_ (fun j => ?_) b <;> simp [Function.comp_apply]
    exact (ih _ _).trans (e ▸ Iff.rfl)

def theoryRealizes {D : Type u} {n : ℕ}
    (Γ : Set (Formula n)) (R : RelationTape D) (t : Fin n → D) : Prop :=
  ∀ p ∈ Γ, p.realize R t

def theoryWithFreshWitness {n : ℕ} (Γ : Set (Formula n)) (ψ : Formula (n+1)) :
    Set (Formula (n+1)) :=
  {ψ} ∪ (fun p : Formula n => p.renameSlots Fin.castSucc) '' Γ

theorem theoryWithFreshWitness_realizes {D : Type u} {n : ℕ} {Γ : Set (Formula n)}
    {ψ : Formula (n+1)} {R : RelationTape D} {t : Fin n → D} {a : D} :
    theoryRealizes (theoryWithFreshWitness Γ ψ) R (Fin.snoc t a) ↔
      theoryRealizes Γ R t ∧ ψ.realize R (Fin.snoc t a) := by
  have e : Fin.snoc t a ∘ Fin.castSucc = t := by
    funext a
    simp [Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun p hp => ?_,h ψ (Or.inl rfl)⟩
    have q := h _ (Or.inr ⟨p,hp,rfl⟩)
    exact e ▸ (p.realize_renameSlots R _ _).mp q
  · rintro ⟨h,hψ⟩ q (hq|⟨p,hp,rfl⟩)
    · exact (show q = ψ from hq).symm ▸ hψ
    · exact (p.realize_renameSlots R _ _).mpr (e.symm ▸ h p hp)

abbrev TapeReduct := ∀ (D : Type u), RelationTape D → RelationTape D

def BaseConsequence (red : TapeReduct.{u}) {n : ℕ}
    (Γ : Set (Formula n)) (p : Formula n) : Prop :=
  ∀ (D : Type u) (R : RelationTape D) (t : Fin n → D),
    theoryRealizes Γ R t → p.realize (red D R) t

def AcceptableCommitment (P : SubformulaFragment) (red : TapeReduct.{u})
    {D : Type u} (R : RelationTape D) {n : ℕ}
    (Γ : Set (Formula n)) (t : Fin n → D) : Prop :=
  ∀ p ∈ P.formulas n, BaseConsequence red Γ p → p.realize R t

/-- The actual witness step in the admissible expansion consistency
construction. The base consequences at the extended tuple must form
a covered saturation test. No witness or extension Boolean value is supplied. -/
theorem witness_acceptable_from_consequence_saturation
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (ψ : Formula (n+1))
    (t : Fin n → D) {C : Type w} (Q : UniformSaturationTest P n Unit C)
    (haccept : AcceptableCommitment P red R Γ t)
    (hEntails : ∀ (E : Type u) (S : RelationTape E) (s : Fin n → E),
      theoryRealizes Γ S s → ∃ b, ψ.realize S (Fin.snoc s b))
    (hre : Q.ExactRead.{u}) (hsat : Q.holds R)
    (hTypes : ∀ p, p ∈ Q.types () ↔
      p ∈ P.formulas (n+1) ∧ BaseConsequence red (theoryWithFreshWitness Γ ψ) p) :
    ∃ a, AcceptableCommitment P red R (theoryWithFreshWitness Γ ψ) (Fin.snoc t a) := by
  have lc : ∀ c, ∃ j a, ∀ p ∈ Q.slices c j, p.realize R (Fin.snoc t a) := by
    intro c
    refine ⟨(),(hre D R t c ()).mp (haccept _ (Q.check_mem c ()) ?_)⟩
    intro E S s hS
    obtain ⟨b,hb⟩ := hEntails E S s hS
    refine (hre E (red E S) s c ()).mpr ⟨b,fun p hp => ?_⟩
    exact ((hTypes p).mp (Q.subbank c () hp)).2 E S _ (theoryWithFreshWitness_realizes.mpr ⟨hS,hb⟩)
  obtain ⟨j,a,ha⟩ := hsat t lc
  cases j
  exact ⟨a,fun p hp h => ha p ((hTypes p).mpr ⟨hp,h⟩)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_renameSlots
#print axioms InvariantsUniversality.GregoryFragment.theoryWithFreshWitness_realizes
#print axioms InvariantsUniversality.GregoryFragment.witness_acceptable_from_consequence_saturation
