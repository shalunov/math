import IUPrinted15124AtomicTest

/-! Two representation checks for §15.12.4. The scalar action on the
generated coefficient ring gives exactly the operations used by the pp
proof. Each finite order or shattering pattern is an original sentence,
so changing the universe of model carriers cannot change either test. -/
open FirstOrder
namespace InvariantsUniversality.ResidualDetector.AtomicTest
noncomputable section
universe u v w

section Scalars
variable {σ : Signature.{v}} {A B M : Type u} [AlgebraOf σ A] [Finite A] [Nonempty A]
  [AlgebraOf σ M] [BooleanAlgebra B] [Nontrivial B]

theorem coefficient_module {T : σ.actualFirstOrderLanguage.Theory}
    {E : Set (Equation σ)} (hA : ModelsEquations E A)
    (hE : EquationsCongruenceModular E A) (hB : ∀ b : B, ¬ IsAtom b)
    (ht : Canonical σ A B T) (ha : Abelian σ A) (hM : M ⊨ T) :
    ∃ G : AddCommGroup M,
      let _ : AddCommGroup M := G
      ∃ (c : σ.Op → M) (t : ∀ p : σ.Op, Fin (σ.arity p) → AddMonoid.End M),
        let R := Subring.closure (Set.range (fun i : Σ p : σ.Op, Fin (σ.arity p) => t i.1 i.2))
        let _ : Module R M := Module.compHom M R.subtype
        ∀ p : σ.Op, ∃ r : Fin (σ.arity p) → R,
          (∀ i, (r i).val = t p i) ∧
          ∀ x : Fin (σ.arity p) → M, AlgebraOf.eval p x = c p + ∑ i, r i • x i := by
  let _ : Nonempty M := canonical_nonempty ht hM
  obtain ⟨G,_,hop⟩ := affine_model hA hE (abelian_iff.mp ha) (canonical_residual hB ht hM)
  let _ : AddCommGroup M := G
  choose c t h using hop
  refine ⟨G,c,t,?_⟩
  intro R _ p
  have hr (i : Fin (σ.arity p)) : t p i ∈ R := Subring.subset_closure ⟨⟨p,i⟩,rfl⟩
  exact ⟨fun i => ⟨t p i, hr i⟩,fun _ => rfl,h p⟩
end Scalars

section FiniteMatrices
variable {L : Language.{v,0}} {V W I J : Type} [Finite V] [Finite W] [Finite I] [Finite J]

private def matrixSentence (φ : L.Formula (V ⊕ W)) (R : I → J → Prop) : L.Sentence := by
  classical
  let idx := (I × V) ⊕ (J × W)
  let rename (i : I) (j : J) : V ⊕ W → Empty ⊕ idx :=
    Sum.elim (fun a => .inr (.inl (i,a))) (fun b => .inr (.inr (j,b)))
  exact Language.Formula.iExs idx (Language.Formula.iInf fun i =>
    Language.Formula.iInf fun j =>
      if R i j then φ.relabel (rename i j) else (φ.relabel (rename i j)).not)

private theorem matrix_read (φ : L.Formula (V ⊕ W)) (R : I → J → Prop)
    (D : Type u) [L.Structure D] :
    D ⊨ matrixSentence φ R ↔ ∃ (x : I → V → D) (y : J → W → D),
      ∀ i j, φ.Realize (Sum.elim (x i) (y j)) ↔ R i j := by
  classical
  let idx := (I × V) ⊕ (J × W)
  let rename (i : I) (j : J) : V ⊕ W → Empty ⊕ idx :=
    Sum.elim (fun a => .inr (.inl (i,a))) (fun b => .inr (.inr (j,b)))
  change Language.Formula.Realize (matrixSentence φ R) (default : Empty → D) ↔ _
  unfold matrixSentence
  rw [Language.Formula.realize_iExs]
  simp only [Language.Formula.realize_iInf]
  have read (z : idx → D) (i : I) (j : J) :
      (if R i j then φ.relabel (rename i j) else (φ.relabel (rename i j)).not).Realize
        (Sum.elim (default : Empty → D) z) ↔
      (φ.Realize (Sum.elim (fun a => z (.inl (i,a))) (fun b => z (.inr (j,b)))) ↔ R i j) := by
    have eq : Sum.elim (default : Empty → D) z ∘ rename i j =
        Sum.elim (fun a => z (.inl (i,a))) (fun b => z (.inr (j,b))) :=
      funext fun x => by cases x <;> rfl
    by_cases h : R i j <;> simp [h,Language.Formula.realize_relabel,eq]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨fun i a => z (.inl (i,a)),fun j b => z (.inr (j,b)),fun i j => (read z i j).mp (h i j)⟩
  · rintro ⟨x,y,h⟩
    let z : idx → D := Sum.elim (Function.uncurry x) (Function.uncurry y)
    exact ⟨z,fun i j => (read z i j).mpr (h i j)⟩
end FiniteMatrices

section Universes
variable {σ : Signature.{v}} [Finite σ.Op] {A B : Type u} [AlgebraOf σ A]
  [Finite A] [Nonempty A] [BooleanAlgebra B] {T : σ.actualFirstOrderLanguage.Theory}
  {V W I J : Type} [Finite V] [Finite W] [Finite I] [Finite J]

private theorem matrix_transfer (ht : Canonical σ A B T)
    (φ : σ.actualFirstOrderLanguage.Formula (V ⊕ W)) (R : I → J → Prop)
    {D : Type*} [σ.actualFirstOrderLanguage.Structure D] (hD : D ⊨ T)
    (x : I → V → D) (y : J → W → D)
    (h : ∀ i j, φ.Realize (Sum.elim (x i) (y j)) ↔ R i j) :
    ∃ (M : Type w) (_ : σ.actualFirstOrderLanguage.Structure M), M ⊨ T ∧
      ∃ (x' : I → V → M) (y' : J → W → M),
        ∀ i j, φ.Realize (Sum.elim (x' i) (y' j)) ↔ R i j := by
  let _ : Small.{w} σ.Op := Countable.toSmall _
  let _ : Small.{w} σ.actualFirstOrderLanguage.Symbols :=
    small_map (MixedProfiles.actualOperationLanguageSymbolsEquiv σ)
  let _ : Nonempty D := canonical_nonempty ht hD
  have hc := canonical_complete ht
  obtain ⟨M⟩ := actual_satisfiable_has_model_in_small_symbol_universe.{w,v,0} hc.1
  have he := hc.models_elementarily_equivalent D M
  have hm := (Language.elementarilyEquivalent_iff.mp he (matrixSentence φ R)).mp
    ((matrix_read φ R D).mpr ⟨x,y,h⟩)
  exact ⟨M,M.struc,M.is_model,(matrix_read φ R M).mp hm⟩

private theorem stable_transfer (ht : Canonical σ A B T)
    (hs : Stable.{w,v} T) : Stable.{u,v} T := by
  intro X Y hX hY φ
  obtain ⟨n,hn,h⟩ := hs X Y φ
  refine ⟨n,hn,?_⟩
  intro D _ hD x y he
  obtain ⟨M,s,hM,a,b,hb⟩ := matrix_transfer.{u,v,w,u} ht φ (· < ·) hD x y he
  exact h M hM a b hb

private theorem formula_ip_transfer (ht : Canonical σ A B T)
    (φ : σ.actualFirstOrderLanguage.Formula (V ⊕ W)) (hp : FormulaIP.{u,v} T φ) :
    FormulaIP.{w,v} T φ := by
  intro n hn
  obtain ⟨D,s,hD,x,y,he⟩ := hp n hn
  exact matrix_transfer ht φ (fun S j => j ∉ S) hD x y he

/-- The universe used to test stability, IP and its fixed atomic witness
may be chosen independently of the generator and of the host bounds. -/
theorem scope_check (ht : Canonical σ A B T) :
    (Stable.{u,v} T ↔ Stable.{w,v} T) ∧
    (IP.{u,v} T ↔ IP.{w,v} T) ∧
    (∀ (X Y : Type) [Finite X] [Finite Y] (φ : σ.actualFirstOrderLanguage.Formula (X ⊕ Y)),
      FormulaIP.{u,v} T φ ↔ FormulaIP.{w,v} T φ) := by
  have stable_to : Stable.{u,v} T → Stable.{w,v} T := by
    intro hs X Y hX hY φ
    obtain ⟨n,hn,h⟩ := hs X Y φ
    refine ⟨n,hn,?_⟩
    intro D _ hD x y he
    obtain ⟨M,s,hM,a,b,hb⟩ := matrix_transfer.{u,v,u,w} ht φ (· < ·) hD x y he
    exact h M hM a b hb
  have ip_to (X Y : Type) [Finite X] [Finite Y]
      (φ : σ.actualFirstOrderLanguage.Formula (X ⊕ Y)) :
      FormulaIP.{u,v} T φ ↔ FormulaIP.{w,v} T φ := by
    refine ⟨formula_ip_transfer ht φ,?_⟩
    intro hp n hn
    obtain ⟨D,s,hD,x,y,he⟩ := hp n hn
    exact matrix_transfer ht φ (fun S j => j ∉ S) hD x y he
  refine ⟨⟨stable_to,stable_transfer ht⟩,⟨?_,?_⟩,ip_to⟩
  · rintro ⟨X,Y,hX,hY,φ,hφ⟩
    exact ⟨X,Y,hX,hY,φ,(ip_to X Y φ).mp hφ⟩
  · rintro ⟨X,Y,hX,hY,φ,hφ⟩
    exact ⟨X,Y,hX,hY,φ,(ip_to X Y φ).mpr hφ⟩
end Universes

#print axioms coefficient_module
#print axioms matrix_read
#print axioms matrix_transfer
#print axioms stable_transfer
#print axioms formula_ip_transfer
#print axioms scope_check
end
end InvariantsUniversality.ResidualDetector.AtomicTest
