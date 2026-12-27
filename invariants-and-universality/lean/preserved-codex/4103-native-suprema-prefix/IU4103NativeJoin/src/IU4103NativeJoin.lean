import IU4103NativeUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ R j U u' v d e S T A B D J K P t b : V}


/-- The same j and its two tables work on every prefix presentation.
For any given P the *same* K is read before quantifying over U or A.
Only the bounds and legality need the properties of P. -/
theorem simultaneousPrefixProgram (H : ZF V) (hw : omega w) (ad : AD w)
    (oa : ord a) (ac : emb (el a) (el w)) (lad : ladder w a L)
    (tw : tower w a L C E Q) (hr : rules R θ)
    (either : countablyManyNoMaxTargets w Q a R ∨ (emb (el θ) (el w) ∧ wellOrderable R)) :
    ∃ j J D, adm Q a θ R j ∧ SupremumTables a θ j J D ∧
      (∀ U d, val D U d ↔ sub U θ ∧ cost Q a θ R U d ∧
        ∀ e, cost Q a θ R U e → le d e) ∧
      ∀ P, ∃ X F K, PrefixProgram Q a θ R X P F ∧ val F j K ∧
        (∀ U u, val J U u → ∀ x y, row Q a x → row Q a y →
          (meet K U x y ↔ meet P u x y)) ∧
        (PrefixGeometry Q a P → legal Q a θ R K ∧
          ∀ U d, val D U d → ∀ A, cls (row Q a) (meet K U) A → emb (el A) (row Q d)) := by
  obtain ⟨j,J,D,aj,h,m⟩ := simultaneousOrdinalAttainment H hw ad oa ac lad tw hr either
  refine ⟨j,J,D,aj,h,m,?_⟩
  intro P
  obtain ⟨X,F,p⟩ := prefixProgramExists H hw oa tw θ R P
  obtain ⟨K,r⟩ := total p.defined aj
  refine ⟨X,F,K,p,r,?_,?_⟩
  · intro U u v x y hx hy
    obtain ⟨s,su⟩ := (h.cutValue _ _).mp v
    exact p.intersection r s su hx hy
  intro geo
  obtain ⟨legalK,bound⟩ := p.programUpper H oa tw hr geo r
  refine ⟨legalK,?_⟩
  intro U d vd
  have hU := (typed h.tails vd).1
  obtain ⟨u,vu⟩ := total h.cuts hU
  exact bound U hU u d ((h.cutValue _ _).mp vu).2 ((h.tailValue _ _ _ vu).mp vd)

/-- Join for a supplied native prefix system. The missing geometric
producer is independent of the ordinal optimization and the rule data. -/
theorem simultaneousOfNativePrefix (H : ZF V) (hw : omega w) (ad : AD w)
    (oa : ord a) (ac : emb (el a) (el w)) (lad : ladder w a L)
    (tw : tower w a L C E Q) (geo : PrefixGeometry Q a P)
    (hr : rules R θ)
    (either : countablyManyNoMaxTargets w Q a R ∨ (emb (el θ) (el w) ∧ wellOrderable R)) :
    simultaneous Q a θ R := by
  obtain ⟨j,J,D,_,h,m,run⟩ := simultaneousPrefixProgram H hw ad oa ac lad tw hr either
  obtain ⟨_,_,K,_,_,_,k⟩ := run P
  obtain ⟨leg,bounds⟩ := k geo
  refine ⟨K,leg,?_⟩
  intro U hU
  obtain ⟨d,v⟩ := total h.tails hU
  obtain ⟨_,costD,least⟩ := (m U d).mp v
  exact ⟨d,costD,least,bounds U d v⟩

end IU4103
