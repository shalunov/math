import Concrete

/-!
Independent-Classes.tex, lines 18–24, 42–48 and 60–66. The induced language
names all parameter-free definable relations, including those defined using
quantification outside the class. A symbol is indexed by the ambient relation
it defines. Formulas defining the same ambient relation share a name.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder

namespace IU.Ch5

variable {M I : Type} (S : Theory M I)

/-- The relational language naming every parameter-free definable relation. -/
def inducedLang : Language.{0,0} where
  Functions _ := Empty
  Relations n := ↥(S.D (Fin n))

instance induced_symbols : Countable (inducedLang S).Symbols := by
  have (n : ℕ) : Countable (S.D (Fin n)) := (S.count _).to_subtype
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, ↥(S.D (Fin n))))
  infer_instance

abbrev inducedClass (c : M) := {b : M // S.E b c}

instance induced_nonempty (c : M) : Nonempty (inducedClass S c) :=
  ⟨⟨c, S.equiv.refl c⟩⟩

instance induced_structure (c : M) : (inducedLang S).Structure (inducedClass S c) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} (p : ↥(S.D (Fin n))) x => p.val (Subtype.val ∘ x)

/-- The complete theory of these restrictions in the actual class. -/
def inducedTheory (c : M) : (inducedLang S).Theory :=
  (inducedLang S).completeTheory (inducedClass S c)

theorem induced_complete (c : M) : (inducedTheory S c).IsComplete :=
  completeTheory.isComplete _ _

/-- A structure on the natural numbers supplies its own relational diagram. -/
def relationCode [(inducedLang S).Structure ℕ] : Code S ℕ :=
  fun n p x => RelMap (L := inducedLang S) (n := n) p x

private def atom {α : Type} {n : ℕ} (p : ↥(S.D (Fin n))) (a : Fin n → α) :
    (inducedLang S).Formula α :=
  Relations.formula (L := inducedLang S) p (fun j => Term.var (a j))

private theorem atom_eval {α N : Type} [(inducedLang S).Structure N] {n : ℕ}
    (p : ↥(S.D (Fin n))) (a : Fin n → α) (x : α → N) :
    (atom S p a).Realize x ↔ RelMap (L := inducedLang S) (n := n) p (x ∘ a) :=
  Formula.realize_rel

private def named {α : Type} [Finite α] {n : ℕ} (P : ↥(S.D α)) (e : α ≃ Fin n) :
    (inducedLang S).Formula α :=
  atom S ⟨_, S.pull P.property e⟩ e.symm

private theorem named_eval (c : M) {α : Type} [Finite α] {n : ℕ}
    (P : ↥(S.D α)) (e : α ≃ Fin n) (x : α → inducedClass S c) :
    (named S P e).Realize x ↔ P.val (Subtype.val ∘ x) := by
  unfold named
  rw [atom_eval]
  change P.val ((Subtype.val ∘ (x ∘ e.symm)) ∘ e) ↔ _
  simp [Function.comp_def]

/-- Existentially bind the distinguished slot while leaving the other
coordinates free. The previous value of the slot is ignored. -/
private noncomputable def bindFirst {L : Language.{0,0}} {α : Type}
    (φ : L.Formula (Option α)) : L.Formula (Option α) :=
  (φ.relabel (plug (Sum.inr ()) (Sum.inl ∘ some))).iExs Unit

private theorem bindFirst_eval {L : Language.{0,0}} {α N : Type} [L.Structure N]
    (φ : L.Formula (Option α)) (x : Option α → N) :
    (bindFirst φ).Realize x ↔ ∃ y, φ.Realize (plug y (x ∘ some)) := by
  let v : Option α → Option α ⊕ Unit := plug (.inr ()) (Sum.inl ∘ some)
  have eq (g : Unit → N) : Sum.elim x g ∘ v = plug (g ()) (x ∘ some) := by
    funext a
    cases a <;> rfl
  unfold bindFirst
  rw [Formula.realize_iExs]
  simp only [Formula.realize_relabel]
  change (∃ g : Unit → N, φ.Realize (Sum.elim x g ∘ v)) ↔ _
  simp only [eq]
  exact ⟨fun ⟨g,hg⟩ => ⟨g (),hg⟩, fun ⟨y,hy⟩ => ⟨fun _ => y,hy⟩⟩

private theorem named_witness (c : M) {α : Type} [Finite α] {n : ℕ}
    (P : ↥(S.D (Option α))) (e : Option α ≃ Fin n) (x : Option α → inducedClass S c) :
    ((named S (classExists S P) e).imp (bindFirst (named S P e))).Realize x := by
  rw [Formula.realize_imp, named_eval, bindFirst_eval]
  let v : Option α → Option α ⊕ Unit := plug (.inr ()) (Sum.inl ∘ some)
  change (∃ g : Unit → M, S.E (g ()) (x none).val ∧
    P.val (Sum.elim (Subtype.val ∘ x) g ∘ v)) → _
  rintro ⟨g,hg,hp⟩
  let y : inducedClass S c := ⟨g (), S.equiv.trans hg (x none).property⟩
  refine ⟨y, (named_eval S c P e _).mpr ?_⟩
  have eq : Subtype.val ∘ plug y (x ∘ some) = Sum.elim (Subtype.val ∘ x) g ∘ v := by
    funext a
    cases a <;> rfl
  rw [eq]
  exact hp

variable (c : M) [(inducedLang S).Structure ℕ] [hmodel : ℕ ⊨ inducedTheory S c]
include hmodel

private theorem same_induced : ℕ ≅[inducedLang S] inducedClass S c := by
  have : inducedClass S c ⊨ inducedTheory S c := by unfold inducedTheory; infer_instance
  exact (induced_complete S c).models_elementarily_equivalent _ _

private theorem induced_valid {α : Type} [Finite α] (φ : (inducedLang S).Formula α)
    (hφ : ∀ x : α → inducedClass S c, φ.Realize x) (x : α → ℕ) : φ.Realize x := by
  obtain ⟨y, hy⟩ := transfer_tests (same_induced S c) (fun _ : Unit => φ) x
  exact (hy ()).mpr (hφ y)

private theorem answer_named {α : Type} [Finite α] {n : ℕ}
    (P : ↥(S.D α)) (e : α ≃ Fin n) (x : α → ℕ) :
    answer S (relationCode S) P x ↔ (named S P e).Realize x := by
  constructor
  · intro h
    exact (atom_eval S _ e.symm x).mpr (h n e)
  · intro h m d
    have tr := induced_valid S c ((named S P e).imp (named S P d))
      (fun y => by rw [Formula.realize_imp, named_eval, named_eval]; exact id) x
    exact (atom_eval S _ d.symm x).mp ((Formula.realize_imp.mp tr) h)

/-- Every ordinary model of the induced theory satisfies the local diagram
criterion. A finite set of questions is transferred using one common tuple,
including its repeated variables and the truth values of negative tests. -/
theorem induced_local : LocalTheory S c (relationCode S) := by
  classical
  constructor
  · intro s
    let u (a : Σ k : ↥s, Fin k.val.1) := a.1.val.2.2 a.2
    obtain ⟨b,hb⟩ := (Set.finite_range u).bddAbove
    let v (k : ↥s) (a : Fin k.val.1) : Fin (b+1) :=
      ⟨k.val.2.2 a, Nat.lt_succ_of_le (hb (Set.mem_range_self (f := u) ⟨k,a⟩))⟩
    let F (k : ↥s) := atom S k.val.2.1 (v k)
    obtain ⟨y,hy⟩ := transfer_tests (same_induced S c) F (fun a => a.val)
    let z (j : ℕ) := if h : j < b+1 then y ⟨j,h⟩ else (⟨c,S.equiv.refl c⟩ : inducedClass S c)
    refine ⟨Subtype.val ∘ z, fun j => (z j).property, fun k hk => ?_⟩
    let a : ↥s := ⟨k,hk⟩
    have eq : z ∘ k.2.2 = y ∘ v a := by
      funext j
      exact dite_eq_left (v a j).isLt
    have h := hy a
    simp only [F, atom_eval] at h
    rw [Function.comp_assoc, eq]
    exact h
  · intro x
    let eqP : ↥(S.D (Fin 2)) := ⟨_, S.eq 0 1⟩
    let φ := (atom S eqP id).iff ((Term.var 0).equal (Term.var 1))
    have valid (y : Fin 2 → inducedClass S c) : φ.Realize y := by
      unfold φ
      rw [Formula.realize_iff, atom_eval, Formula.realize_equal]
      exact Subtype.val_injective.eq_iff
    have eq := induced_valid S c φ valid x
    simp only [φ, Formula.realize_iff, atom_eval, Formula.realize_equal] at eq
    exact eq
  · intro α _ P x hx
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Option α)
    have ht := induced_valid S c _ (named_witness S c P e) (plug 0 x)
    have hex := (Formula.realize_imp.mp ht) ((answer_named S c _ e _).mp hx)
    obtain ⟨y,hy⟩ := (bindFirst_eval _ _).mp hex
    exact ⟨y,(answer_named S c P e _).mpr hy⟩

end IU.Ch5

#print axioms IU.Ch5.induced_symbols
#print axioms IU.Ch5.induced_complete
#print axioms IU.Ch5.induced_local
