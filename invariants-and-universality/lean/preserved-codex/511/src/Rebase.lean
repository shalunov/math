import Framework
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Lattice

/-! Embedding the prescribed countable models in the designated classes,
Independent-Classes.tex, `ind:thm:class`, lines 60–66. -/

namespace IU.Ch5

variable {M I : Type} {T : Theory M I}

/-- Countable diagrams over one parameter are realized when each finite
subdiagram is realized. In `P k`, the `none` coordinate names the parameter. -/
def Rich (T : Theory M I) : Prop :=
  ∀ (c : M) (K : Type) [Countable K] (A : K → Type) [∀ k, Finite (A k)]
    (P : ∀ k, (Option (A k) → M) → Prop) (v : ∀ k, A k → ℕ),
    (∀ k, P k ∈ T.D (Option (A k))) →
    (∀ s : Finset K, ∃ x : ℕ → M, ∀ k ∈ s, P k (plug c (x ∘ v k))) →
    ∃ x : ℕ → M, ∀ k, P k (plug c (x ∘ v k))

private theorem allDef {α β : Type} [Finite α] [Finite β] (a : α)
    (P : β → (α → M) → Prop) (hP : ∀ b, P b ∈ T.D α) :
    (fun x => ∀ b, P b x) ∈ T.D α := by
  classical
  have aux (s : Finset β) : (fun x => ∀ b ∈ s, P b x) ∈ T.D α := by
    induction s using Finset.induction_on with
    | empty => simpa using T.eq a a
    | @insert b s _ ih => simpa using T.conj (hP b) ih
  let := Fintype.ofFinite β
  simpa using aux Finset.univ

/-- Transfer the existential assertion for a single finite diagram. -/
private theorem transfer {c d : M} {i : I} (hc : T.tag c = some i) (hd : T.tag d = some i)
    {α : Type} [Finite α] {P : (α → M) → Prop} (hP : P ∈ T.D α)
    (x : α → M) (hx : ∀ a, T.E (x a) c) (hp : P x) :
    ∃ y : α → M, (∀ a, T.E (y a) d) ∧ P y := by
  let := Fintype.ofFinite α
  have he : (fun z : Unit ⊕ α → M => ∀ a, T.E (z (.inr a)) (z (.inl ()))) ∈ T.D _ :=
    allDef (α := Unit ⊕ α) (β := α) (.inl ()) _ (fun a => T.defined (α := Unit ⊕ α) (.inr a) (.inl ()))
  have hQ := T.proj (T.conj he (T.pull hP Sum.inr))
  have inv (a b : M) (hab : T.E a b) :
      (∃ y : α → M, (∀ j, T.E (y j) a) ∧ P y) ↔
      (∃ y : α → M, (∀ j, T.E (y j) b) ∧ P y) :=
    ⟨fun ⟨y, hy, h⟩ => ⟨y, fun j => T.equiv.trans (hy j) hab, h⟩,
     fun ⟨y, hy, h⟩ => ⟨y, fun j => T.equiv.trans (hy j) (T.equiv.symm hab), h⟩⟩
  exact (T.same hc hd _ hQ inv).mp ⟨x, hx, hp⟩

/-- The restriction of any countable tuple's complete diagram can be
realized in every class of the same imaginary type. -/
private theorem copyDiagram (rich : Rich T) {c d : M} {i : I}
    (hc : T.tag c = some i) (hd : T.tag d = some i) {f : ℕ → M} (hf : ∀ n, T.E (f n) c) :
    ∃ g : ℕ → M, (∀ n, T.E (g n) d) ∧ Agree T f g (Equiv.refl ℕ) := by
  classical
  have (n : ℕ) : Countable (T.D (Fin n)) := (T.count _).to_subtype
  let K := Σ n : ℕ, (T.D (Fin n)) × (Fin n → ℕ)
  let A (k : K) := Fin k.1
  let v (k : K) : A k → ℕ := k.2.2
  let R (k : K) (x : A k → M) := k.2.1.val (f ∘ v k) ↔ k.2.1.val x
  have hR (k : K) : R k ∈ T.D (A k) := by
    by_cases h : k.2.1.val (f ∘ v k)
    · simpa only [R, h, true_iff] using k.2.1.property
    · simpa only [R, h, false_iff] using T.neg k.2.1.property
  let P (k : K) (z : Option (A k) → M) :=
    (∀ a, T.E (z (some a)) (z none)) ∧ R k (z ∘ some)
  have hP (k : K) : P k ∈ T.D (Option (A k)) :=
    T.conj (allDef none _ (fun a => T.defined (some a) none)) (T.pull (hR k) some)
  have fs (s : Finset K) : ∃ x : ℕ → M, ∀ k ∈ s, P k (plug d (x ∘ v k)) := by
    let u : (Σ k : ↥s, A k.val) → ℕ := fun a => v a.1.val a.2
    obtain ⟨b, hb⟩ := (Set.finite_range u).bddAbove
    let w (k : ↥s) (a : A k.val) : Fin (b+1) :=
      ⟨v k.val a, Nat.lt_succ_of_le (hb (Set.mem_range_self (f := u) ⟨k, a⟩))⟩
    have hQ : (fun x : Fin (b+1) → M => ∀ k : ↥s, R k.val (x ∘ w k)) ∈ T.D _ :=
      allDef 0 _ (fun k => T.pull (hR k.val) (w k))
    obtain ⟨y, hy, hq⟩ := transfer hc hd hQ (fun j => f j.val) (fun j => hf j.val)
      (fun _ => Iff.rfl)
    let x (j : ℕ) := if h : j < b+1 then y ⟨j, h⟩ else d
    refine ⟨x, fun k hk => ?_⟩
    have eq : x ∘ v k = y ∘ w ⟨k, hk⟩ := by
      funext a
      exact dite_eq_left (w ⟨k, hk⟩ a).isLt
    rw [eq]
    exact ⟨fun a => hy _, hq ⟨k, hk⟩⟩
  obtain ⟨g, hg⟩ := rich d K A P v hP fs
  refine ⟨g, fun n => ?_, ?_⟩
  · exact (hg ⟨1, ⟨_, T.eq 0 0⟩, fun _ => n⟩).1 0
  intro α _ Q hQ x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let k : K := ⟨n, ⟨_, T.pull hQ e⟩, x ∘ e.symm⟩
  have hk : Q ((f ∘ (x ∘ e.symm)) ∘ e) ↔ Q ((g ∘ (x ∘ e.symm)) ∘ e) := (hg k).2
  simpa [Function.comp_def] using hk

/-- The witness may be required to be in the class of a tuple entry.
This is a parameter-free formula with one additional free variable. -/
private theorem localEx {α : Type} [Finite α] {P : (Option α → M) → Prop}
    (hP : P ∈ T.D (Option α)) :
    (fun x : Option α → M => ∃ y, T.E y (x none) ∧ P (plug y (x ∘ some))) ∈
      T.D (Option α) := by
  let := Fintype.ofFinite α
  let j : Option α → Option α ⊕ Unit := plug (.inr ()) (Sum.inl ∘ some)
  have h := T.proj (T.conj
    (T.defined (α := Option α ⊕ Unit) (.inr ()) (.inl none)) (T.pull hP j))
  have eq (x : Option α → M) (y : Unit → M) :
      Sum.elim x y ∘ j = plug (y ()) (x ∘ some) := by
    funext a
    cases a <;> rfl
  suffices e : (fun x : Option α → M => ∃ y, T.E y (x none) ∧ P (plug y (x ∘ some))) =
      (fun x : Option α → M => ∃ y : Unit → M, T.E (y ()) (x none) ∧
        P (Sum.elim x y ∘ j)) by rw [e]; exact h
  funext x
  apply propext
  simp only [eq]
  exact ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨y, hy⟩ => ⟨y (), hy⟩⟩

/-- Realize the same countable induced structure on the requested class.
Agreement on all named restrictions includes witness formulas and equality. -/
theorem rebase (rich : Rich T) {c d : M} {i : I}
    (hc : T.tag c = some i) (hd : T.tag d = some i) {f : ℕ → M} (hf : ClassModel T c f) :
    ∃ g, ClassModel T d g ∧ Agree T f g (Equiv.refl ℕ) := by
  obtain ⟨g, hg, ag⟩ := copyDiagram rich hc hd hf.2.1
  refine ⟨g, ⟨?_, hg, ?_⟩, ag⟩
  · intro m n he
    exact hf.1 ((ag (Option Unit) _ (T.eq none (some ())) (plug m (fun _ => n))).mpr he)
  intro α _ P hP x h
  obtain ⟨y, hy, hp⟩ := h
  have hx := ag (Option α) _ (localEx hP) (plug 0 x)
  obtain ⟨w, hw, hw'⟩ := hx.mpr ⟨y, T.equiv.trans hy (T.equiv.symm (hg 0)), hp⟩
  obtain ⟨n, hn⟩ := hf.2.2 α P hP x ⟨w, T.equiv.trans hw (hf.2.1 0), hw'⟩
  have eq (z : ℕ → M) : z ∘ plug n x = plug (z n) (z ∘ x) := by
    funext a
    cases a <;> rfl
  refine ⟨n, ?_⟩
  have ht : P (f ∘ plug n x) ↔ P (g ∘ plug n x) := ag _ P hP (plug n x)
  rw [eq, eq] at ht
  exact ht.mp hn

end IU.Ch5

#print axioms IU.Ch5.rebase
