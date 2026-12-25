import IUGregoryFiniteExpansionPairTheory

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Literal theory in the original vocabulary plus four tape predicates
and one graph predicate. The question whether this family is Σ₁ over A
is separate from its exact models. -/
def finiteExpansionPairTheory (P : SubformulaFragment) : Set (Formula 0) :=
  {q | q=graphTotalAxiom ∨ q=graphFunctionalAxiom ∨ q=graphInjectiveAxiom ∨
    q=graphNonSurjectiveAxiom ∨ ∃ (n : ℕ) (p : Formula n), p ∈ P.formulas n ∧ q=p.finitePairElementarity}

theorem finiteExpansionPairTheory_exact {D : Type u} (P : SubformulaFragment)
    (R : RelationTape D) (C : FiniteTapeCodec D) (E : D → D → Prop) :
    theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0 ↔
      ∃ e : D → D, Injective e ∧ ¬ Surjective e ∧
        (∀ a b, E a b ↔ e a=b) ∧
        ∀ n (p : Formula n), p ∈ P.formulas n → ∀ t,
          p.realize R t ↔ p.realize C.interpret (e ∘ t) := by
  constructor
  · intro h
    have ht := (realize_graphTotalAxiom C R E).mp (h _ (Or.inl rfl))
    have hf := (realize_graphFunctionalAxiom C R E).mp (h _ (Or.inr (Or.inl rfl)))
    have hi := (realize_graphInjectiveAxiom C R E).mp (h _ (Or.inr (Or.inr (Or.inl rfl))))
    have hn := (realize_graphNonSurjectiveAxiom C R E).mp (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    choose e he using ht
    have hg (a b : D) : E a b ↔ e a=b := ⟨hf a (e a) b (he a),fun q => q ▸ he a⟩
    refine ⟨e,fun x y eq => hi x y (e y) (eq ▸ he x) (he y),?_,hg,?_⟩
    · rintro surj
      obtain ⟨b,hb⟩ := hn
      obtain ⟨a,ha⟩ := surj b
      exact hb a ((hg a b).mpr ha)
    · intro n p hp t
      exact (p.realize_finitePairElementarity C R E).mp
        (h _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨n,p,hp,rfl⟩))))) _ _ (fun i => he (t i))
  · rintro ⟨e,hi,hn,hg,hel⟩ q hq
    rcases hq with h|h|h|h|⟨n,p,hp,h⟩ <;> subst q
    · exact (realize_graphTotalAxiom C R E).mpr (fun a => ⟨e a,(hg a _).mpr rfl⟩)
    · exact (realize_graphFunctionalAxiom C R E).mpr (fun a b c hab hac =>
        ((hg a b).mp hab).symm.trans ((hg a c).mp hac))
    · exact (realize_graphInjectiveAxiom C R E).mpr (fun a b c hac hbc =>
        hi (((hg a c).mp hac).trans ((hg b c).mp hbc).symm))
    · have hx : ∃ b, ∀ a, e a ≠ b := by
        unfold Surjective at hn
        push Not at hn
        exact hn
      obtain ⟨b,hb⟩ := hx
      exact (realize_graphNonSurjectiveAxiom C R E).mpr ⟨b,fun a hn => hb a ((hg a b).mp hn)⟩
    · refine (p.realize_finitePairElementarity C R E).mpr (fun t s hts => ?_)
      have e₁ : e ∘ t = s := funext (fun i => (hg (t i) (s i)).mp (hts i))
      exact e₁ ▸ hel n p hp t

/-- The seed really is an expansion of the original countable model,
not an expansion on a padded other set. The larger model is recovered
up to a genuine transport equivalence from the five-predicate code. -/
theorem finitePairSeed_exists {D E : Type u} [Countable D] [Infinite D]
    [Countable E] [Infinite E] (P : SubformulaFragment) (R : RelationTape D) (S : RelationTape E)
    (f : D → E) (hf : Injective f) (hn : ¬ Surjective f)
    (he : ∀ n (p : Formula n), p ∈ P.formulas n → ∀ t, p.realize R t ↔ p.realize S (f ∘ t)) :
    ∃ C : FiniteTapeCodec D, ∃ g : D → D,
      theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge (fun a b => g a=b))) Fin.elim0 := by
  obtain ⟨e⟩ : Nonempty (D ≃ E) := nonempty_equiv_of_countable
  let S' : RelationTape D := fun k l t => S k l (e ∘ t)
  obtain ⟨C,hC⟩ := FiniteTapeCodec.represent_every_countable_infinite_tape S'
  let g : D → D := e.symm ∘ f
  refine ⟨C,g,(finiteExpansionPairTheory_exact P R C _).mpr
    ⟨g,e.symm.injective.comp hf,?_,fun _ _ => Iff.rfl,?_⟩⟩
  · intro hg
    exact hn (show Surjective f from fun b => by
      obtain ⟨a,ha⟩ := hg (e.symm b)
      exact ⟨a,e.symm.injective ha⟩)
  · intro n p hp t
    rw [hC]
    have ep : e ∘ (g ∘ t) = f ∘ t := by
      funext i
      simp [g,Function.comp_apply]
    refine (he n p hp t).trans ?_
    rw [← ep]
    exact (p.realize_iff_of_surjective S' S e e.surjective
      (fun a b => ⟨congrArg e,fun h => e.injective h⟩) (fun _ _ _ => Iff.rfl) (g ∘ t)).symm

/-- The seed transfers acceptability of exactly the same expansion
theory to any model with the same chosen base-fragment sentence theory.
No extension of the latter model is hypothesized. -/
theorem seed_transfer_of_same_fragment_sentences
    {D E : Type u} (P : SubformulaFragment) (red : TapeReduct.{u})
    (Γ : Set (Formula 0)) (seed : RelationTape D) (R : RelationTape E)
    (hΓ : theoryRealizes Γ seed Fin.elim0)
    (hSame : ∀ p ∈ P.formulas 0,
      p.realize (red D seed) Fin.elim0 ↔ p.realize R Fin.elim0) :
    AcceptableCommitment P red R Γ Fin.elim0 :=
  fun p hp cons => (hSame p hp).mp (cons D seed Fin.elim0 hΓ)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.finiteExpansionPairTheory_exact
#print axioms InvariantsUniversality.GregoryFragment.finitePairSeed_exists
#print axioms InvariantsUniversality.GregoryFragment.seed_transfer_of_same_fragment_sentences
