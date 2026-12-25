import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead

open Set FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]
variable {B C : Type u} [BooleanAlgebra B] [BooleanAlgebra C]

/-- The exact single additional algebra-valued witness in a
finite marked tuple. This predicate is used only inside the induction;
the theorem exported for atomless bases must derive both instances. -/
def ExtendsOccupiedPatterns (B C A : Type u) [BooleanAlgebra B] [BooleanAlgebra C] : Prop :=
  ∀ (V : Type) [Finite V] (a : V → BooleanPower B A) (b : V → BooleanPower C A),
    occupiedTuplePatterns a = occupiedTuplePatterns b →
    ∀ x : BooleanPower C A, ∃ y : BooleanPower B A,
      occupiedTuplePatterns (Sum.elim a (fun _ : Unit => y)) =
        occupiedTuplePatterns (Sum.elim b (fun _ : Unit => x))

private theorem occupied_reindex {V W : Type}
    (a : V → BooleanPower B A) (f : W → V) :
    occupiedTuplePatterns (a ∘ f) =
      (fun r : V → A => r ∘ f) '' occupiedTuplePatterns a := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨fun i => a i p,Set.mem_range_self p,rfl⟩
  · rintro ⟨r,⟨p,rfl⟩,rfl⟩
    exact ⟨p,rfl⟩

private def snocPosition (V : Type) (n : ℕ) : V ⊕ Fin (n+1) → (V ⊕ Fin n) ⊕ Unit :=
  Sum.elim (fun i => .inl (.inl i))
    (Fin.lastCases (.inr ()) (fun i => .inl (.inr i)))

private theorem snoc_reindex {V : Type} {n : ℕ} {D : Type u}
    (v : V → D) (x : Fin n → D) (a : D) :
    (Sum.elim (Sum.elim v x) (fun _ : Unit => a)) ∘ snocPosition V n =
      Sum.elim v (Fin.snoc x a) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [snocPosition,Function.comp_apply,Sum.elim_inr,Fin.lastCases_last,Fin.snoc_last]
    · simp only [snocPosition,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,Fin.lastCases_castSucc,Fin.snoc_castSucc]

private theorem occupied_snoc {V : Type} {n : ℕ}
    {v : V → BooleanPower B A} {w : V → BooleanPower C A}
    {x : Fin n → BooleanPower B A} {y : Fin n → BooleanPower C A}
    {b : BooleanPower B A} {c : BooleanPower C A}
    (h : occupiedTuplePatterns (Sum.elim (Sum.elim v x) (fun _ : Unit => b)) =
         occupiedTuplePatterns (Sum.elim (Sum.elim w y) (fun _ : Unit => c))) :
    occupiedTuplePatterns (Sum.elim v (Fin.snoc x b)) =
      occupiedTuplePatterns (Sum.elim w (Fin.snoc y c)) := by
  rw [← snoc_reindex v x b,← snoc_reindex w y c,occupied_reindex,occupied_reindex,h]

/-- Exact induction over Mathlib's entire original-language formula
syntax, not merely positive or quantifier-free formulas. The all
step matches one actual power witness and leaves the old variables
and their slots untouched. -/
theorem actual_bounded_formula_realize_of_same_occupied
    (hBC : ExtendsOccupiedPatterns B C A) (hCB : ExtendsOccupiedPatterns C B A)
    {V : Type} [Finite V] {n : ℕ} (φ : σ.actualFirstOrderLanguage.BoundedFormula V n) :
    ∀ (v : V → BooleanPower B A) (w : V → BooleanPower C A)
      (x : Fin n → BooleanPower B A) (y : Fin n → BooleanPower C A),
      occupiedTuplePatterns (Sum.elim v x) = occupiedTuplePatterns (Sum.elim w y) →
      (φ.Realize v x ↔ φ.Realize w y) := by
  induction φ with
  | falsum => intro v w x y h; exact Iff.rfl
  | equal s t =>
    intro v w x y h
    exact same_occupied_patterns_preserve_atomic_equalities (Sum.elim v x) (Sum.elim w y) h s t
  | rel r ts =>
    exact Empty.elim r
  | imp φ ψ ihφ ihψ =>
    intro v w x y h
    change (φ.Realize v x → ψ.Realize v x) ↔ (φ.Realize w y → ψ.Realize w y)
    have hφ := ihφ v w x y h
    have hψ := ihψ v w x y h
    exact ⟨fun f z => hψ.1 (f (hφ.2 z)),fun f z => hψ.2 (f (hφ.1 z))⟩
  | all φ ih =>
    intro v w x y h
    simp only [FirstOrder.Language.BoundedFormula.realize_all]
    constructor
    · intro hx c
      let _ := Fintype.ofFinite V
      obtain ⟨b,hb⟩ := hBC _ (Sum.elim v x) (Sum.elim w y) h c
      exact (ih v w (Fin.snoc x b) (Fin.snoc y c) (occupied_snoc hb)).1 (hx b)
    · intro hy b
      let _ := Fintype.ofFinite V
      obtain ⟨c,hc⟩ := hCB _ (Sum.elim w y) (Sum.elim v x) h.symm b
      exact (ih v w (Fin.snoc x b) (Fin.snoc y c) (occupied_snoc hc.symm)).2 (hy c)

/-- Original induced Boolean-power embedding with all first-order
formulas preserved, as soon as the actual splitting theorem provides
its two finite witness pattern transfers. -/
def actual_boolean_power_elementary_of_pattern_extension
    (e : BoundedLatticeHom B C) (he : Function.Injective e)
    (hBC : ExtendsOccupiedPatterns B C A) (hCB : ExtendsOccupiedPatterns C B A) :
    σ.actualFirstOrderLanguage.ElementaryEmbedding (BooleanPower B A) (BooleanPower C A) where
  toFun := (booleanPowerHomOfBooleanHom (σ := σ) e).toFun
  map_formula' _ φ a := by
    let f := (booleanPowerHomOfBooleanHom (σ := σ) (A := A) e).toFun
    change φ.Realize (f ∘ a) ↔ φ.Realize a
    change FirstOrder.Language.BoundedFormula.Realize φ (f ∘ a) Fin.elim0 ↔
      FirstOrder.Language.BoundedFormula.Realize φ a Fin.elim0
    have h : f ∘ (Sum.elim a (Fin.elim0 : Fin 0 → BooleanPower B A)) =
        Sum.elim (f ∘ a) (Fin.elim0 : Fin 0 → BooleanPower C A) := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact Fin.elim0 j
    have hp := occupiedTuplePatterns_pullback (σ := σ) e he
      (Sum.elim a (Fin.elim0 : Fin 0 → BooleanPower B A))
    change occupiedTuplePatterns (f ∘ (Sum.elim a (Fin.elim0 : Fin 0 → BooleanPower B A))) = _ at hp
    rw [h] at hp
    exact (actual_bounded_formula_realize_of_same_occupied hBC hCB φ
      a (f ∘ a) Fin.elim0 Fin.elim0 hp.symm).symm

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_bounded_formula_realize_of_same_occupied
#print axioms InvariantsUniversality.ResidualDetector.actual_boolean_power_elementary_of_pattern_extension
