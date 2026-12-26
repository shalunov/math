import IU15124Canonical
import Mathlib.ModelTheory.Satisfiability

/-!
# Countably infinite models and categoricity in §15.12.1

The two theories are treated separately. In the atomless case the elementary
inclusion transfers the public representatives for all formulas. For the
companion, existential closure transfers the primitive fragment. The public
blockers turn a finite list of primitive decisions into one primitive
extension request. Both arguments use the same countable back-and-forth.

The final theorem is `AtomicTest.canonical_countably_infinite_and_categorical`.
-/

open FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v

/-! ## Countable back-and-forth -/

section
variable {L : Language.{v,0}} {T : L.Theory}

namespace CountableBackForth

/-- Extension of a pair of tuples with the same complete type by one coordinate. -/
def TupleExtension (T : L.Theory) : Prop :=
  ∀ (M N : Language.Theory.ModelType.{v,0,u} T) {n : ℕ} (x : Fin n → M) (y : Fin n → N),
    (∀ φ : L.Formula (Fin n), φ.Realize x ↔ φ.Realize y) →
    ∀ a : M, ∃ b : N, ∀ ψ : L.Formula (Fin (n+1)),
      ψ.Realize (Fin.snoc x a : Fin (n+1) → M) ↔ ψ.Realize (Fin.snoc y b : Fin (n+1) → N)

private structure Stage (M N : Language.Theory.ModelType.{v,0,u} T) where
  n : ℕ
  x : Fin n → M
  y : Fin n → N
  same : ∀ φ : L.Formula (Fin n), φ.Realize x ↔ φ.Realize y

variable {M N : Language.Theory.ModelType.{v,0,u} T}

private def Stage.graph (s : Stage M N) : Set (M × N) :=
  {p | ∃ i, s.x i = p.1 ∧ s.y i = p.2}

/-- An equality test makes repeated occurrences consistent. -/
private theorem Stage.unique (s : Stage M N) {a : M} {b c : N}
    (hb : (a,b) ∈ s.graph) (hc : (a,c) ∈ s.graph) : b = c := by
  obtain ⟨i, hix, hiy⟩ := hb
  obtain ⟨j, hjx, hjy⟩ := hc
  exact hiy.symm.trans (((s.same ((Language.Term.var i).equal (.var j))).mp
    (hix.trans hjx.symm)).trans hjy)

private theorem Stage.step (he : TupleExtension.{u,v} T) (s : Stage M N) (a : M) (b : N) :
    ∃ t : Stage M N, s.graph ⊆ t.graph ∧ (∃ d, (a,d) ∈ t.graph) ∧ (∃ c, (c,b) ∈ t.graph) := by
  obtain ⟨d, hd⟩ := he M N s.x s.y s.same a
  let x : Fin (s.n+1) → M := Fin.snoc s.x a
  let y : Fin (s.n+1) → N := Fin.snoc s.y d
  obtain ⟨c, hc⟩ := he N M y x (fun φ => (hd φ).symm) b
  refine ⟨⟨s.n+2, Fin.snoc x c, Fin.snoc y b, fun φ => (hc φ).symm⟩, ?_,
    ⟨d, (Fin.last s.n).castSucc, ?_, ?_⟩, ⟨c, Fin.last (s.n+1), ?_, ?_⟩⟩
  · rintro p ⟨i, hi, hj⟩
    exact ⟨i.castSucc.castSucc, by simpa [x] using hi, by simpa [y] using hj⟩
  all_goals simp [x, y]

/-- Consecutive stages cover successively enumerated elements on *both* sides. -/
private theorem stages [Countable M] [Countable N] (hc : T.IsComplete)
    (he : TupleExtension.{u,v} T) :
    ∃ S : ℕ → Stage M N, Monotone (fun k => (S k).graph) ∧
      (∀ a : M, ∃ b k, (a,b) ∈ (S k).graph) ∧ (∀ b : N, ∃ a k, (a,b) ∈ (S k).graph) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat M
  obtain ⟨g, hg⟩ := exists_surjective_nat N
  let s₀ : Stage M N := ⟨0, default, default, fun φ => by
    have h := (hc.models_elementarily_equivalent M N).realize_sentence
      (φ.relabel (Fin.elim0 : Fin 0 → Empty))
    simpa only [Language.Sentence.Realize, Language.Formula.realize_relabel,
      Unique.eq_default (_ ∘ (Fin.elim0 : Fin 0 → Empty))] using h⟩
  let S : ℕ → Stage M N :=
    Nat.rec s₀ fun k s => (s.step he (f k) (g k)).choose
  have hs (k : ℕ) : (S k).graph ⊆ (S (k+1)).graph ∧
      (∃ d, (f k,d) ∈ (S (k+1)).graph) ∧ (∃ c, (c,g k) ∈ (S (k+1)).graph) :=
    ((S k).step he (f k) (g k)).choose_spec
  refine ⟨S, monotone_nat_of_le_succ fun k => (hs k).1, ?_, ?_⟩
  · intro a
    obtain ⟨k, rfl⟩ := hf a
    obtain ⟨d, hd⟩ := (hs k).2.1
    exact ⟨d, k+1, hd⟩
  · intro b
    obtain ⟨k, rfl⟩ := hg b
    obtain ⟨c, hc'⟩ := (hs k).2.2
    exact ⟨c, k+1, hc'⟩

#print axioms Stage.unique
#print axioms Stage.step
#print axioms stages

end CountableBackForth

open CountableBackForth

/-- Each finite tuple lies in one common stage, so the resulting bijection is elementary.
The elementary map laws cover all arities, including nullary operations. -/
theorem categorical_of_tuple_extension (hc : T.IsComplete) (he : TupleExtension.{u,v} T) :
    (ℵ₀ : Cardinal.{u}).Categorical T := by
  intro M N hM hN
  let _ : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
  let _ : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
  obtain ⟨S, hm, hdom, hcod⟩ := stages (M := M) (N := N) hc he
  obtain ⟨f, hf⟩ := Classical.skolem.mp hdom
  obtain ⟨k, hk⟩ := Classical.skolem.mp hf
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, l, hl⟩ := hcod b
    exact ⟨a, (S (max (k a) l)).unique (hm (le_max_left _ _) (hk a))
      (hm (le_max_right _ _) hl)⟩
  have hmap : ∀ {n} (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize (f ∘ x) ↔ φ.Realize x := by
    intro n φ x
    obtain ⟨l, hl⟩ := (Set.finite_range (k ∘ x)).bddAbove
    have hall (i : Fin n) : ∃ j, (S l).x j = x i ∧ (S l).y j = f (x i) :=
      hm (show k (x i) ≤ l from hl ⟨i, rfl⟩) (hk (x i))
    obtain ⟨j, hj⟩ := Classical.skolem.mp hall
    have hx : (S l).x ∘ j = x := funext fun i => (hj i).1
    have hy : (S l).y ∘ j = f ∘ x := funext fun i => (hj i).2
    simpa only [Language.Formula.realize_relabel, hx, hy] using
      ((S l).same (φ.relabel j)).symm
  let e : M ↪ₑ[L] N := ⟨f, @hmap⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨e.injective, hsurj⟩
           map_fun' := fun _ _ => e.map_fun _ _
           map_rel' := fun _ _ => e.map_rel _ _ }⟩

/-- A finite list of representatives at the next arity isolates the complete type
of the extended tuple by a single conjunction of signed formulas. -/
theorem categorical_of_finite_formulas (hc : T.IsComplete)
    (hr : ∀ n : ℕ, ∃ S : Set (L.Formula (Fin n)), S.Finite ∧
      ∀ φ : L.Formula (Fin n), ∃ ψ ∈ S, ∀ (M : Language.Theory.ModelType.{v,0,u} T)
      (x : Fin n → M), φ.Realize x ↔ ψ.Realize x) :
    (ℵ₀ : Cardinal.{u}).Categorical T := by
  classical
  apply categorical_of_tuple_extension hc
  intro M N n x y h a
  obtain ⟨S, hS, rep⟩ := hr (n+1)
  let _ : Finite S := hS
  let x' : Fin (n+1) → M := Fin.snoc x a
  let lit : S → L.Formula (Fin (n+1)) := fun p =>
    if p.val.Realize x' then p.val else p.val.not
  let θ := Language.Formula.iInf lit
  have hθ : θ.Realize x' := by
    apply Language.Formula.realize_iInf.mpr
    intro p
    by_cases hp : p.val.Realize x' <;> simp [lit, hp]
  let r : Fin (n+1) → Fin n ⊕ Unit := Fin.snoc Sum.inl (.inr ())
  let χ := (θ.relabel r).iExs Unit
  have hx : χ.Realize x := by
    apply Language.Formula.realize_iExs.mpr
    refine ⟨fun _ => a, Language.Formula.realize_relabel.mpr ?_⟩
    simpa only [r, Fin.comp_snoc, Sum.elim_comp_inl, Sum.elim_inr] using hθ
  obtain ⟨w, hw⟩ := Language.Formula.realize_iExs.mp ((h χ).mp hx)
  let y' : Fin (n+1) → N := Fin.snoc y (w ())
  have hy : θ.Realize y' := by
    simpa only [r, Fin.comp_snoc, Sum.elim_comp_inl, Sum.elim_inr] using
      Language.Formula.realize_relabel.mp hw
  refine ⟨w (), fun φ => ?_⟩
  obtain ⟨ψ, hψ, hrep⟩ := rep φ
  refine (hrep M x').trans (Iff.trans ?_ (hrep N y').symm)
  have hsat := Language.Formula.realize_iInf.mp hy ⟨ψ, hψ⟩
  by_cases htrue : ψ.Realize x'
  · exact iff_of_true htrue (by simpa [lit, htrue] using hsat)
  · exact iff_of_false htrue (by simpa [lit, htrue] using hsat)

#print axioms categorical_of_tuple_extension
#print axioms categorical_of_finite_formulas

end

/-! ## Conjunction and projection with disjoint witness blocks -/

noncomputable section

abbrev TuplePrimitive (σ : Signature.{v}) (n : ℕ) := Σ m, ActualPrimitiveMatrix σ n m

namespace TuplePrimitive

variable {σ : Signature.{v}} {n m k l : ℕ}

def formula (p : TuplePrimitive σ n) : σ.actualFirstOrderLanguage.Formula (Fin n) :=
  p.2.originalPrimitiveFormula

private def reindex (d : ActualPrimitiveMatrix σ n m) (f : Fin n ⊕ Fin m → Fin k ⊕ Fin l) :
    ActualPrimitiveMatrix σ k l := by
  classical
  let rename (t : Term σ (Fin n ⊕ Fin m)) := originalOperationTerm (t.actualFirstOrderTerm.relabel f)
  exact ⟨d.positive.image (Prod.map rename rename), d.negative.image (Prod.map rename rename)⟩

private theorem reindex_iff (d : ActualPrimitiveMatrix σ n m)
    (f : Fin n ⊕ Fin m → Fin k ⊕ Fin l) {X : Type u} [AlgebraOf σ X]
    (x : Fin n → X) (a : Fin m → X) (y : Fin k → X) (b : Fin l → X)
    (h : Sum.elim y b ∘ f = Sum.elim x a) :
    (reindex d f).realizesAt y b ↔ d.realizesAt x a := by
  classical
  simp only [ActualPrimitiveMatrix.realizesAt, ActualPrimitiveMatrix.positiveAt,
    ActualPrimitiveMatrix.negativeAt, reindex, Finset.forall_mem_image, Prod.map_fst,
    Prod.map_snd, originalOperationTerm_eval, Language.Term.realize_relabel,
    Term.actualFirstOrderTerm_realize, h]

private def merge (p q : ActualPrimitiveMatrix σ n m) : ActualPrimitiveMatrix σ n m := by
  classical
  exact ⟨p.positive ∪ q.positive, p.negative ∪ q.negative⟩

private theorem merge_iff (p q : ActualPrimitiveMatrix σ n m)
    {X : Type u} [AlgebraOf σ X] (x : Fin n → X) (a : Fin m → X) :
    (merge p q).realizesAt x a ↔ p.realizesAt x a ∧ q.realizesAt x a := by
  classical
  simp only [ActualPrimitiveMatrix.realizesAt, ActualPrimitiveMatrix.positiveAt,
    merge, Finset.forall_mem_union]
  exact and_and_and_comm

private theorem pair (p q : TuplePrimitive σ n) :
    ∃ r : TuplePrimitive σ n, ∀ (X : Type u) [AlgebraOf σ X] (x : Fin n → X),
      r.formula.Realize x ↔ p.formula.Realize x ∧ q.formula.Realize x := by
  obtain ⟨m, d⟩ := p
  obtain ⟨l, e⟩ := q
  let f : Fin n ⊕ Fin m → Fin n ⊕ Fin (m + l) := Sum.map id (Fin.castAdd l)
  let g : Fin n ⊕ Fin l → Fin n ⊕ Fin (m + l) := Sum.map id (Fin.natAdd m)
  refine ⟨⟨m + l, merge (reindex d f) (reindex e g)⟩, ?_⟩
  intro X _ x
  simp only [formula, ActualPrimitiveMatrix.originalPrimitiveFormula_realize_iff,
    merge_iff]
  constructor
  · rintro ⟨b, hd, he⟩
    exact ⟨⟨b ∘ Fin.castAdd l, (reindex_iff d f x _ x b
      (funext fun i => by cases i <;> rfl)).mp hd⟩,
      ⟨b ∘ Fin.natAdd m, (reindex_iff e g x _ x b
        (funext fun i => by cases i <;> rfl)).mp he⟩⟩
  · rintro ⟨⟨a, hd⟩, ⟨b, he⟩⟩
    refine ⟨Fin.append a b, (reindex_iff d f x a x _ ?_).mpr hd,
      (reindex_iff e g x b x _ ?_).mpr he⟩
    · funext i
      cases i with
      | inl => rfl
      | inr j => exact Fin.append_left a b j
    · funext i
      cases i with
      | inl => rfl
      | inr j => exact Fin.append_right a b j

/-- One primitive formula expresses all the requests, including for the empty family. -/
theorem conjoin (s : Finset (TuplePrimitive σ n)) :
    ∃ q : TuplePrimitive σ n, ∀ (X : Type u) [AlgebraOf σ X] (x : Fin n → X),
      q.formula.Realize x ↔ ∀ p ∈ s, p.formula.Realize x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨0, ∅, ∅⟩, ?_⟩
    intro X _ x
    simp [formula, ActualPrimitiveMatrix.originalPrimitiveFormula_realize_iff,
      ActualPrimitiveMatrix.realizesAt, ActualPrimitiveMatrix.positiveAt]
  | insert p s _ ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := pair.{u,v} p q
    refine ⟨r, ?_⟩
    intro X _ x
    rw [hr X x, hq X x, Finset.forall_mem_insert]

/-- Binding the last free coordinate puts it after the previous witnesses. -/
theorem project (p : TuplePrimitive σ (n + 1)) :
    ∃ q : TuplePrimitive σ n, ∀ (X : Type u) [AlgebraOf σ X] (x : Fin n → X),
      q.formula.Realize x ↔ ∃ a : X, p.formula.Realize (Fin.snoc x a) := by
  obtain ⟨m, d⟩ := p
  let f : Fin (n + 1) ⊕ Fin m → Fin n ⊕ Fin (m + 1) :=
    Sum.elim (Fin.snoc Sum.inl (Sum.inr (Fin.last m))) (Sum.inr ∘ Fin.castSucc)
  refine ⟨⟨m + 1, reindex d f⟩, ?_⟩
  intro X _ x
  simp only [formula, ActualPrimitiveMatrix.originalPrimitiveFormula_realize_iff]
  have h (b : Fin m → X) (a : X) :
      (reindex d f).realizesAt x (Fin.snoc b a) ↔ d.realizesAt (Fin.snoc x a) b := by
    apply reindex_iff
    funext i
    cases i with
    | inl i => cases i using Fin.lastCases <;> simp [f]
    | inr i => simp [f]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w (Fin.last m), Fin.init w, (h _ _).mp ?_⟩
    rwa [Fin.snoc_init_self]
  · rintro ⟨a, b, hb⟩
    exact ⟨Fin.snoc b a, (h b a).mpr hb⟩

#print axioms reindex_iff
#print axioms merge_iff
#print axioms pair
#print axioms conjoin
#print axioms project

end TuplePrimitive
end

/-! ## Primitive extensions in the companion -/

namespace CompanionTuples
noncomputable section

variable {σ : Signature.{v}} {A X Y : Type u} [AlgebraOf σ A] [Finite A] [Nonempty A]
  [AlgebraOf σ X] [AlgebraOf σ Y] {n : ℕ}

local notation "𝕋" => actualNativeNonemptyCompanionTheory σ A

/-- Primitive agreement asks about the given pair of tuples, with their
coordinates in order. The two algebra structures can be different. -/
def Agree (σ : Signature.{v}) {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
    (x : Fin n → X) (y : Fin n → Y) : Prop :=
  ∀ p : TuplePrimitive σ n, p.formula.Realize x ↔ p.formula.Realize y

theorem Agree.symm {x : Fin n → X} {y : Fin n → Y} (h : Agree σ x y) :
    Agree σ y x := fun p => (h p).symm

variable [Finite σ.Op]

/-- The cofinal atomless power need not satisfy the companion. The ordinary
embedding suffices because each of the matrices is existential. -/
private theorem in_power (hX : X ⊨ 𝕋) :
    ∃ D : BooleanCarrier.{u}, (∀ b : D.Carrier, ¬ IsAtom b) ∧
      ∃ j : Hom σ X (BooleanPower D.Carrier A),
        ∀ (p : TuplePrimitive σ n) (x : Fin n → X),
          p.formula.Realize x ↔ p.formula.Realize (j.toFun ∘ x) := by
  obtain ⟨D, hD, j, hj⟩ := actual_residual_embeds_in_atomless_power
    (actualNativeNonemptyCompanion_models_iff_residual_primitive.mp hX).1
  have ec := actual_native_companion_models_iff_ec.mp hX
  refine ⟨D, hD, j, fun p x => ⟨p.2.actualPrimitiveFormula_preserved_by_hom j hj x, ?_⟩⟩
  exact ec.2 _ booleanPower_isResidual j hj p.formula
    p.2.actualPrimitive_originalFormula_isExistential x

/-- Apply the public representative theorem to the exact primitive fragment,
then reflect both formulas along the same embedding. -/
private theorem representatives (n : ℕ) :
    ∃ S : Set (TuplePrimitive σ n), S.Finite ∧
      ∀ p : TuplePrimitive σ n, ∃ q ∈ S, ∀ (X : Type u) [AlgebraOf σ X],
        X ⊨ 𝕋 → ∀ x : Fin n → X, p.formula.Realize x ↔ q.formula.Realize x := by
  classical
  obtain ⟨F, hF, sub, rep⟩ := actual_finite_representatives_modulo_atomless_powers
    (σ := σ) (A := A) (Set.range (TuplePrimitive.formula (σ := σ) (n := n)))
  have pick : ∀ f : F, ∃ p : TuplePrimitive σ n, p.formula = f.val :=
    fun f => sub f.property
  choose q hq using pick
  let _ := hF.to_subtype
  refine ⟨Set.range q, Set.finite_range _, ?_⟩
  intro p
  obtain ⟨f, hf, he⟩ := rep p.formula ⟨p, rfl⟩
  let i : F := ⟨f, hf⟩
  refine ⟨q i, Set.mem_range_self i, ?_⟩
  intro X _ hX x
  obtain ⟨D, hD, j, hj⟩ := in_power (n := n) hX
  refine (hj p x).trans (Iff.trans ?_ (hj (q i) x).symm)
  rw [hq i]
  exact he D.Carrier hD _

/-- At a false representative, the original companion axiom supplies a
true graph blocker. It rules out the representative in every other
companion model by passing both formulas to an atomless power. -/
private theorem decide_at (hX : X ⊨ 𝕋) (x : Fin n → X) (p : TuplePrimitive σ n) :
    ∃ d : TuplePrimitive σ n, d.formula.Realize x ∧
      ∀ (Y : Type u) [AlgebraOf σ Y], Y ⊨ 𝕋 → ∀ y : Fin n → Y,
        d.formula.Realize y → (p.formula.Realize x ↔ p.formula.Realize y) := by
  have h := (Language.Theory.model_union_iff.mp hX).1
  have ax := h.realize_of_mem (ActualCompanion.axiomSentence (A := A) p.2)
    (Or.inr ⟨n, p.1, p.2, rfl⟩)
  by_cases hp : p.formula.Realize x
  · exact ⟨p, hp, fun _ _ _ _ hy => iff_of_true hp hy⟩
  obtain ⟨b, hb⟩ := ((ActualCompanion.realize_axiom_iff (A := A) p.2).mp ax x).resolve_left hp
  obtain ⟨k, hk⟩ := ActualCompanion.blockerRepresentatives_subset (A := A) n b.property.1
  obtain ⟨m, r, hr⟩ := k.exists_actual_primitive_formula
  let d : TuplePrimitive σ n := ⟨m, r⟩
  refine ⟨d, (hr X x).mpr (hk.symm ▸ hb), ?_⟩
  intro Y _ hY y hy
  obtain ⟨D, hD, j, hj⟩ := in_power (n := n) hY
  have hb' : b.val.Realize (j.toFun ∘ y) := hk ▸ (hr _ _).mp ((hj d y).mp hy)
  exact iff_of_false hp fun hpy => b.property.2 D.Carrier hD _ hb' ((hj p y).mp hpy)

/-- A finite conjunction of true primitive formulas isolates the whole
primitive type of this tuple among companion models. -/
theorem isolate (hX : X ⊨ 𝕋) (x : Fin n → X) :
    ∃ d : TuplePrimitive σ n, d.formula.Realize x ∧
      ∀ (Y : Type u) [AlgebraOf σ Y], Y ⊨ 𝕋 → ∀ y : Fin n → Y,
        d.formula.Realize y → Agree σ x y := by
  classical
  obtain ⟨S, hs, rep⟩ := representatives (σ := σ) (A := A) n
  choose d hd using fun p : S => decide_at hX x p.val
  let _ := hs.to_subtype
  obtain ⟨q, hq⟩ := TuplePrimitive.conjoin.{u,v} (Set.finite_range d).toFinset
  refine ⟨q, (hq X x).mpr ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).mp hp
    exact (hd i).1
  · intro Y _ hY y hy p
    obtain ⟨r, hr, he⟩ := rep p
    let i : S := ⟨r, hr⟩
    have ht := (hq Y y).mp hy (d i) ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self i))
    exact (he X hX x).trans (((hd i).2 Y hY y ht).trans (he Y hY y).symm)

/-- Binding the new coordinate in its isolating matrix gives a request
over the old tuple alone. -/
theorem extend (hX : X ⊨ 𝕋) (hY : Y ⊨ 𝕋)
    {x : Fin n → X} {y : Fin n → Y} (h : Agree σ x y) (a : X) :
    ∃ b : Y, Agree σ (Fin.snoc x a) (Fin.snoc y b) := by
  obtain ⟨d, hd, iso⟩ := isolate hX (Fin.snoc x a)
  obtain ⟨q, hq⟩ := TuplePrimitive.project.{u,v} d
  obtain ⟨b, hb⟩ := (hq Y y).mp ((h q).mp ((hq X x).mpr ⟨a, hd⟩))
  exact ⟨b, iso Y hY _ hb⟩

omit [Finite σ.Op] in
/-- An arbitrary equality of original terms is a primitive request with
no witnesses. The parameter positions come first, then the bound positions. -/
private theorem atomic {k : ℕ} (s t : σ.actualFirstOrderLanguage.Term (Fin n ⊕ Fin k))
    (x : Fin n → X) (y : Fin n → Y) (z : Fin k → X) (w : Fin k → Y)
    (h : Agree σ (Fin.append x z) (Fin.append y w)) :
    s.realize (Sum.elim x z) = t.realize (Sum.elim x z) ↔
    s.realize (Sum.elim y w) = t.realize (Sum.elim y w) := by
  classical
  let r : Fin n ⊕ Fin k → Fin (n + k) ⊕ Fin 0 :=
    Sum.inl ∘ Sum.elim (Fin.castAdd k) (Fin.natAdd n)
  let d : ActualPrimitiveMatrix σ (n + k) 0 :=
    ⟨{(originalOperationTerm (s.relabel r), originalOperationTerm (t.relabel r))}, ∅⟩
  have hr {D : Type u} (a : Fin n → D) (b : Fin k → D) (c : Fin 0 → D) :
      Sum.elim (Fin.append a b) c ∘ r = Sum.elim a b := by
    funext i
    cases i with
    | inl j => exact Fin.append_left a b j
    | inr j => exact Fin.append_right a b j
  have test (D : Type u) [AlgebraOf σ D] (a : Fin n → D) (b : Fin k → D) :
      d.originalPrimitiveFormula.Realize (Fin.append a b) ↔
        s.realize (Sum.elim a b) = t.realize (Sum.elim a b) := by
    rw [d.originalPrimitiveFormula_realize_iff]
    simp [d, ActualPrimitiveMatrix.realizesAt, ActualPrimitiveMatrix.positiveAt,
      originalOperationTerm_eval, Language.Term.realize_relabel, hr]
  exact (test X x z).symm.trans ((h ⟨0, d⟩).trans (test Y y w))

/-- Induction on stock formulas. The universal quantifier uses the
one-coordinate extension in each direction. -/
theorem all_formulas (hX : X ⊨ 𝕋) (hY : Y ⊨ 𝕋)
    {k : ℕ} (φ : σ.actualFirstOrderLanguage.BoundedFormula (Fin n) k) (x : Fin n → X) (y : Fin n → Y)
    (z : Fin k → X) (w : Fin k → Y) (h : Agree σ (Fin.append x z) (Fin.append y w)) :
    φ.Realize x z ↔ φ.Realize y w := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t => exact atomic s t x y z w h
  | rel r _ => exact Empty.elim r
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ z w h) (ih₂ z w h)
  | all _ ih =>
    rw [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_all]
    constructor
    · intro hx b
      obtain ⟨a, ha⟩ := extend hY hX h.symm b
      apply (ih (Fin.snoc z a) (Fin.snoc w b) ?_).mp (hx a)
      rw [Fin.append_snoc, Fin.append_snoc]
      exact ha.symm
    · intro hy a
      obtain ⟨b, hb⟩ := extend hX hY h a
      apply (ih (Fin.snoc z a) (Fin.snoc w b) ?_).mpr (hy b)
      rw [Fin.append_snoc, Fin.append_snoc]
      exact hb

theorem extend_formulas (hX : X ⊨ 𝕋) (hY : Y ⊨ 𝕋)
    (x : Fin n → X) (y : Fin n → Y)
    (h : ∀ φ : σ.actualFirstOrderLanguage.Formula (Fin n), φ.Realize x ↔ φ.Realize y) (a : X) :
    ∃ b : Y, ∀ φ : σ.actualFirstOrderLanguage.Formula (Fin (n+1)),
      φ.Realize (Fin.snoc x a) ↔ φ.Realize (Fin.snoc y b) := by
  obtain ⟨b, hb⟩ := extend hX hY (x := x) (y := y) (fun p => h p.formula) a
  refine ⟨b, fun φ => all_formulas hX hY φ _ _ Fin.elim0 Fin.elim0 ?_⟩
  rw [Fin.append_elim0, Fin.append_elim0]
  exact hb

#print axioms Agree.symm
#print axioms in_power
#print axioms representatives
#print axioms decide_at
#print axioms atomic
#print axioms isolate
#print axioms extend
#print axioms all_formulas
#print axioms extend_formulas

end
end CompanionTuples

/-! ## Existence on the original carriers -/

section
variable {σ : Signature.{v}} {A B₀ : Type u} [AlgebraOf σ A] [Finite A]
  [Nontrivial A] [BooleanAlgebra B₀] [Nontrivial B₀]

include σ in
/-- Finite clopen partitions supply powers of unbounded size. The clopen
fiber bound gives the opposite inequality. -/
private theorem countably_infinite_power_15121
    (hB : ∀ b : B₀, ¬ IsAtom b) (hBc : #B₀ ≤ ℵ₀) :
    #(BooleanPower B₀ A) = ℵ₀ := by
  refine le_antisymm (booleanPower_card_le_infinite ℵ₀ le_rfl hBc) (Cardinal.aleph0_le.mpr ?_)
  intro n
  obtain ⟨e⟩ := AtomicTest.finite_power_embedding (σ := σ) (A := A) hB (n + 1) (Nat.succ_pos n)
  calc
    (n : Cardinal.{u}) ≤ ((n + 1 : ℕ) : Cardinal.{u}) := Nat.cast_le.mpr (Nat.le_succ n)
    _ ≤ #A ^ ((n + 1 : ℕ) : Cardinal.{u}) :=
      (Cardinal.cantor' _ (Cardinal.one_lt_iff_nontrivial.mpr inferInstance)).le
    _ = #(ULift.{u} (Fin (n + 1)) → A) := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_uLift, Cardinal.lift_mk_fin]
    _ ≤ #(BooleanPower B₀ A) := Cardinal.mk_le_of_injective e.injective

#print axioms countably_infinite_power_15121

/-- The specified Boolean power itself has cardinality ℵ₀. -/
theorem actual_atomless_power_countably_infinite_model
    (hB : ∀ b : B₀, ¬ IsAtom b) (hBc : #B₀ ≤ ℵ₀) :
    ∃ M : Language.Theory.ModelType.{v,0,u} (actualAtomlessPowerTheory σ B₀ A), #M = ℵ₀ :=
  ⟨actualAtomlessPowerTheoryModel (σ := σ) (A := A) hB ⟨B₀⟩ hB,
    countably_infinite_power_15121 (σ := σ) (A := A) hB hBc⟩

/-- The companion extension of the same power retains its cardinality
by injectivity and the upper bound on the extension. -/
theorem actual_native_companion_countably_infinite_model [Finite σ.Op]
    (hB : ∀ b : B₀, ¬ IsAtom b) (hBc : #B₀ ≤ ℵ₀) :
    ∃ M : Language.Theory.ModelType.{v,0,u} (actualNativeNonemptyCompanionTheory σ A),
      #M = ℵ₀ := by
  have h := countably_infinite_power_15121 (σ := σ) (A := A) hB hBc
  let E := actualBoundedNativeCompanionExtension (σ := σ) (A := A)
    (BooleanPower B₀ A) booleanPower_isResidual ℵ₀ le_rfl h.le
  exact ⟨E.asModel, le_antisymm E.size_le (h.ge.trans (Cardinal.mk_le_of_injective E.inj))⟩

end

/-! ## Categoricity of the two canonical theories -/

variable {σ : Signature.{v}} {A B₀ : Type u} [AlgebraOf σ A] [Finite A] [Nonempty A]
  [BooleanAlgebra B₀] [Nontrivial B₀]

/-- Pull the public finite representatives back along the elementary
inclusion of the *given* model into its atomless power enlargement. -/
theorem actual_atomless_theory_formula_representatives (hB : ∀ b : B₀, ¬ IsAtom b)
    (n : ℕ) :
    ∃ S : Set (σ.actualFirstOrderLanguage.Formula (Fin n)), S.Finite ∧
      ∀ φ : σ.actualFirstOrderLanguage.Formula (Fin n), ∃ ψ ∈ S,
        ∀ (M : Language.Theory.ModelType.{v,0,u} (actualAtomlessPowerTheory σ B₀ A))
          (x : Fin n → M), φ.Realize x ↔ ψ.Realize x := by
  obtain ⟨S, hS, _, rep⟩ := actual_finite_representatives_modulo_atomless_powers
    (n := n) (σ := σ) (A := A) Set.univ
  refine ⟨S, hS, fun φ => ?_⟩
  obtain ⟨ψ, hψ, he⟩ := rep φ (Set.mem_univ _)
  refine ⟨ψ, hψ, fun M x => ?_⟩
  let D := actualBoundedAtomlessTheoryModelExtension hB M (max #M ℵ₀)
    (le_max_right _ _) (le_max_left _ _)
  exact (D.inclusion.map_formula φ x).symm.trans
    ((he D.base.Carrier D.atomless _).trans (D.inclusion.map_formula ψ x))

variable [Finite σ.Op]

/-- Countable categoricity of the complete theory of the specified power. -/
theorem actual_atomless_power_aleph0_categorical (hB : ∀ b : B₀, ¬ IsAtom b) :
    (ℵ₀ : Cardinal.{u}).Categorical (actualAtomlessPowerTheory σ B₀ A) := by
  apply categorical_of_finite_formulas
    (AtomicTest.canonical_complete (σ := σ) (A := A) (B := B₀) (Or.inr rfl))
  exact actual_atomless_theory_formula_representatives hB

/-- Every original companion structure is recovered on the same carrier.
Apply the primitive extension argument there and transfer satisfaction
back using the public roundtrip theorem. -/
theorem actual_native_companion_aleph0_categorical :
    (ℵ₀ : Cardinal.{u}).Categorical (actualNativeNonemptyCompanionTheory σ A) := by
  apply categorical_of_tuple_extension ActualCompanionCompleteness.actual_native_companion_isComplete
  intro M N n x y h a
  let _ : AlgebraOf σ M := actualAlgebraOfFirstOrderStructure M.struc
  let _ : AlgebraOf σ N := actualAlgebraOfFirstOrderStructure N.struc
  have hM := (actualNativeTheory_model_roundtrip M.struc _).mpr M.is_model
  have hN := (actualNativeTheory_model_roundtrip N.struc _).mpr N.is_model
  obtain ⟨b, hb⟩ := CompanionTuples.extend_formulas hM hN x y (fun φ =>
    (actualNativeBoundedFormula_realize_roundtrip M.struc φ x default).trans
      ((h φ).trans (actualNativeBoundedFormula_realize_roundtrip N.struc φ y default).symm)) a
  refine ⟨b, fun φ => ?_⟩
  exact (actualNativeBoundedFormula_realize_roundtrip M.struc φ (Fin.snoc x a) default).symm.trans
    ((hb φ).trans (actualNativeBoundedFormula_realize_roundtrip N.struc φ (Fin.snoc y b) default))

/-- The countable-model clause for either of the two public theories. -/
theorem AtomicTest.canonical_countably_infinite_and_categorical
    (hB : ∀ b : B₀, ¬ IsAtom b) (hBc : #B₀ ≤ ℵ₀)
    {T : σ.actualFirstOrderLanguage.Theory} (ht : AtomicTest.Canonical σ A B₀ T)
    (hA : Nontrivial A) :
    (∃ M : Language.Theory.ModelType.{v,0,u} T, #M = ℵ₀) ∧
      (ℵ₀ : Cardinal.{u}).Categorical T := by
  rcases ht with rfl | rfl
  · exact ⟨actual_native_companion_countably_infinite_model hB hBc,
      actual_native_companion_aleph0_categorical⟩
  · exact ⟨actual_atomless_power_countably_infinite_model hB hBc,
      actual_atomless_power_aleph0_categorical hB⟩

#print axioms actual_atomless_theory_formula_representatives
#print axioms actual_atomless_power_countably_infinite_model
#print axioms actual_native_companion_countably_infinite_model
#print axioms actual_atomless_power_aleph0_categorical
#print axioms actual_native_companion_aleph0_categorical
#print axioms AtomicTest.canonical_countably_infinite_and_categorical

end InvariantsUniversality.ResidualDetector
