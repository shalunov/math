import IUActualSurvivalSyntax

/-! Finite witness reflection for actual inclusions. In the forward direction
the two predicates can differ. For the converse the predicate on the smaller
domain is the restriction of the very same ambient predicate. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark
universe u

variable {A B D X Y : ZFSet.{u}}

/-- A witness can be taken in the subdomain while still testing in X. -/
def Witnesses (D : ZFSet.{u}) (h : Y ⊆ X) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] (φ : language.Formula (I ⊕ Fin 1)) (v : I → ↥Y) (x : X),
    @Formula.Realize language _ (structureOn D X) _ φ
      (Sum.elim (inclusion h ∘ v) (fun _ => x)) →
    ∃ y : Y, @Formula.Realize language _ (structureOn D X) _ φ
      (Sum.elim (inclusion h ∘ v) (fun _ => inclusion h y))

theorem elementary_finite (h : Y ⊆ X) (e : Elementary B Y D X) {I : Type} [Finite I]
    (φ : language.Formula I) (v : I → ↥Y) :
    @Formula.Realize language _ (structureOn D X) _ φ (inclusion h ∘ v) ↔
    @Formula.Realize language _ (structureOn B Y) _ φ v := by
  let := structureOn D X
  let := structureOn B Y
  let := Fintype.ofFinite I
  let f := Fintype.equivFin I
  obtain ⟨_, he⟩ := e
  have m := he (φ.relabel f) (v ∘ f.symm)
  simpa only [Formula.realize_relabel, Function.comp_def, Equiv.symm_apply_apply] using m

theorem witnesses_of_elementary (h : Y ⊆ X) (e : Elementary B Y D X) : Witnesses D h := by
  let := structureOn D X
  let := structureOn B Y
  intro I _ φ v x hx
  have he := elementary_finite h e (φ.iExs (Fin 1)) v
  rw [Formula.realize_iExs, Formula.realize_iExs] at he
  obtain ⟨w, hw⟩ := he.mp ⟨fun _ => x, hx⟩
  let := Fintype.ofFinite I
  have t := (elementary_finite h e φ (Sum.elim v w)).mpr hw
  refine ⟨w 0, ?_⟩
  have eq : inclusion h ∘ Sum.elim v w =
      Sum.elim (inclusion h ∘ v) (fun _ => inclusion h (w 0)) := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => rw [Fin.eq_zero j]; rfl
  rwa [eq] at t

/-- Put just the last bound level in the witness slot. -/
def witnessSlot {I : Type} {k : ℕ} : I ⊕ Fin (k+1) → (I ⊕ Fin k) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl i)) (Fin.lastCases (.inr 0) fun i => .inl (.inr i))

theorem realize_witnessSlot {M : Type*} [language.Structure M] {I : Type} {k : ℕ}
    (φ : language.BoundedFormula I (k+1)) (v : I → M) (w : Fin k → M) (x : M) :
    (φ.toFormula.relabel witnessSlot).Realize
      (Sum.elim (Sum.elim v w) (fun _ => x)) ↔ φ.Realize v (Fin.snoc w x) := by
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have eq : (Sum.elim (Sum.elim v w) (fun _ : Fin 1 => x) ∘ witnessSlot) ∘ Sum.inr =
      Fin.snoc w x := by
    funext j
    cases j using Fin.lastCases with
    | last => simp [witnessSlot]
    | cast i => simp [witnessSlot]
  rw [eq]
  rfl

theorem term_included [language.Structure ↥Y] [language.Structure ↥X]
    (h : Y ⊆ X) {I : Type} {k : ℕ} (v : I → ↥Y) (w : Fin k → ↥Y)
    (t : language.Term (I ⊕ Fin k)) :
    (t.realize (Sum.elim (inclusion h ∘ v) (inclusion h ∘ w))).val =
      (t.realize (Sum.elim v w)).val := by
  cases t with
  | var i => cases i <;> rfl
  | func F _ => exact Empty.elim F

/-- At the universal quantifier reflect an actual counterexample into Y. -/
theorem elementary_bd_of_witnesses (h : Y ⊆ X) (hw : Witnesses A h)
    {I : Type} [Finite I] {k : ℕ} (φ : language.BoundedFormula I k)
    (v : I → ↥Y) (w : Fin k → ↥Y) :
    @BoundedFormula.Realize language _ (structureOn A X) _ _ φ
      (inclusion h ∘ v) (inclusion h ∘ w) ↔
    @BoundedFormula.Realize language _ (structureOn A Y) _ _ φ v w := by
  let := structureOn A X
  let := structureOn A Y
  induction φ with
  | falsum => exact Iff.rfl
  | equal t r => simp only [BoundedFormula.Realize, Subtype.ext_iff, term_included]
  | rel R ts =>
    cases R with
    | mem =>
      change ((ts 0).realize (Sum.elim (inclusion h ∘ v) (inclusion h ∘ w))).val ∈
        ((ts 1).realize (Sum.elim (inclusion h ∘ v) (inclusion h ∘ w))).val ↔
        ((ts 0).realize (Sum.elim v w)).val ∈ ((ts 1).realize (Sum.elim v w)).val
      rw [term_included, term_included]
    | pred =>
      change ((ts 0).realize (Sum.elim (inclusion h ∘ v) (inclusion h ∘ w))).val ∈ A ↔
        ((ts 0).realize (Sum.elim v w)).val ∈ A
      rw [term_included]
  | imp _ _ l r => exact imp_congr (l w) (r w)
  | @all k φ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro t y
      have a := ih (Fin.snoc w y)
      rw [Fin.comp_snoc] at a
      exact a.mp (t _)
    · intro t x
      by_contra hx
      have eq : inclusion h ∘ Sum.elim v w =
          Sum.elim (inclusion h ∘ v) (inclusion h ∘ w) := by
        funext i
        cases i <;> rfl
      let := Fintype.ofFinite I
      have f := hw (φ.toFormula.relabel witnessSlot).not (Sum.elim v w) x
      simp only [eq, Formula.realize_not, realize_witnessSlot] at f
      obtain ⟨y, hy⟩ := f hx
      have a := (ih (Fin.snoc w y)).mpr (t y)
      rw [Fin.comp_snoc] at a
      exact hy a

theorem elementary_of_witnesses (h : Y ⊆ X) (w : Witnesses A h) : Elementary A Y A X := by
  refine ⟨h, fun _ φ v => ?_⟩
  have e := elementary_bd_of_witnesses h w φ v default
  rw [Unique.eq_default (inclusion h ∘ (default : Fin 0 → ↥Y))] at e
  exact e

end IU.CardinalFoundation.Survival
