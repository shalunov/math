import Codes
import Mathlib.Basic.Finite.Sum

/-! The induced theories of `ind:thm:class`, Independent-Classes.tex,
lines 18–24, 45–48, and 60–66. The input criteria on a countable
relational structure involve only finite truth tests and witnesses in ℕ. -/

namespace IU.Ch5

variable {M I : Type} (T : Theory M I)

/-- A named relation and a tuple on which the code gives its truth value. -/
abbrev LocalAsk := Σ n : ℕ, ↥(T.D (Fin n)) × (Fin n → ℕ)

/-- Read a relation on any finite set of coordinates by reindexing. -/
def answer (q : Code T ℕ) {α : Type} [Finite α] (P : ↥(T.D α)) (x : α → ℕ) : Prop :=
  ∀ (n : ℕ) (e : α ≃ Fin n), q n ⟨_,T.pull P.property e⟩ (x ∘ e.symm)

/-- Quantify the first variable of P over the class containing the
distinguished entry. The class is specified by a variable, so this
is again a named parameter-free relation. -/
def classExists {α : Type} [Finite α] (P : ↥(T.D (Option α))) : ↥(T.D (Option α)) :=
  ⟨_,T.proj (T.conj
    (T.defined (α := Option α ⊕ Unit) (.inr ()) (.inl none))
    (T.pull P.property (plug (.inr ()) (Sum.inl ∘ some))))⟩

/-- Finite positive and negative diagrams must occur in the original
class, equality must be literal equality, and any true existential test
on the class must have a witness in the countable structure. -/
structure LocalTheory (c : M) (q : Code T ℕ) : Prop where
  finite_tests : ∀ s : Finset (LocalAsk T), ∃ x : ℕ → M, (∀ n, T.E (x n) c) ∧
    ∀ k ∈ s, (q k.1 k.2.1 k.2.2 ↔ k.2.1.val (x ∘ k.2.2))
  equality : ∀ x : Fin 2 → ℕ, q 2 ⟨_,T.eq 0 1⟩ x ↔ x 0 = x 1
  witness : ∀ (α : Type) [Finite α] (P : ↥(T.D (Option α))) (x : α → ℕ),
    answer T q (classExists T P) (plug 0 x) → ∃ n, answer T q P (plug n x)

variable {T}

private theorem answer_diagram {α : Type} [Finite α] (f : ℕ → M)
    (P : ↥(T.D α)) (x : α → ℕ) :
    answer T (diagram T f) P x ↔ P.val (f ∘ x) := by
  constructor
  · intro h
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
    simpa [diagram, Function.comp_def] using h n e
  · intro h n e
    simpa [diagram, Function.comp_def] using h

private theorem answer_plug {α : Type} [Finite α] (f : ℕ → M)
    (P : ↥(T.D (Option α))) (x : α → ℕ) (n : ℕ) :
    answer T (diagram T f) P (plug n x) ↔ P.val (plug (f n) (f ∘ x)) := by
  rw [answer_diagram]
  have eq : f ∘ plug n x = plug (f n) (f ∘ x) := by
    funext a
    cases a <;> rfl
  rw [eq]

private theorem answer_exists {α : Type} [Finite α] {c : M} {f : ℕ → M}
    (hf : T.E (f 0) c) (P : ↥(T.D (Option α))) (x : α → ℕ) :
    answer T (diagram T f) (classExists T P) (plug 0 x) ↔
    ∃ y, T.E y c ∧ P.val (plug y (f ∘ x)) := by
  rw [answer_plug]
  let z := plug (f 0) (f ∘ x)
  let v : Option α → Option α ⊕ Unit := plug (.inr ()) (Sum.inl ∘ some)
  have eq (g : Unit → M) : Sum.elim z g ∘ v = plug (g ()) (f ∘ x) := by
    funext a
    cases a <;> rfl
  change (∃ g : Unit → M, T.E (g ()) (f 0) ∧ P.val (Sum.elim z g ∘ v)) ↔ _
  simp only [eq]
  exact ⟨fun ⟨g, hg, h⟩ => ⟨g (), T.equiv.trans hg hf, h⟩,
    fun ⟨y, hy, h⟩ => ⟨fun _ => y, T.equiv.trans hy (T.equiv.symm hf), h⟩⟩

/-- The same simultaneous tuple realizes all the finite diagrams. The extra
natural number paired with each test imposes class membership on every entry. -/
private theorem local_tuple (rich : Rich T) {c : M} {q : Code T ℕ}
    (h : LocalTheory T c q) : ∃ f, (∀ n, T.E (f n) c) ∧ diagram T f = q := by
  classical
  have (n : ℕ) : Countable (T.D (Fin n)) := (T.count _).to_subtype
  let K := LocalAsk T × ℕ
  let A (k : K) := Option (Fin k.1.1)
  let v (k : K) : A k → ℕ := plug k.2 k.1.2.2
  let R (k : LocalAsk T) (x : Fin k.1 → M) := q k.1 k.2.1 k.2.2 ↔ k.2.1.val x
  have hR (k : LocalAsk T) : R k ∈ T.D (Fin k.1) := by
    by_cases hq : q k.1 k.2.1 k.2.2
    · simpa only [R,hq,true_iff] using k.2.1.property
    · simpa only [R,hq,false_iff] using T.neg k.2.1.property
  let P (k : K) (z : Option (A k) → M) :=
    T.E (z (some none)) (z none) ∧ R k.1 (z ∘ some ∘ some)
  have hP (k : K) : P k ∈ T.D (Option (A k)) :=
    T.conj (T.defined (some none) none) (T.pull (hR k.1) (some ∘ some))
  have fs (s : Finset K) : ∃ f, ∀ k ∈ s, P k (plug c (f ∘ v k)) := by
    obtain ⟨x,hx,hq⟩ := h.finite_tests (s.image Prod.fst)
    exact ⟨x, fun k hk => ⟨hx k.2, hq k.1 (Finset.mem_image_of_mem _ hk)⟩⟩
  obtain ⟨f,hf⟩ := rich c K A P v hP fs
  refine ⟨f,fun n => ?_,?_⟩
  · exact (hf (⟨1,⟨_,T.eq 0 0⟩, fun _ => 0⟩,n)).1
  · funext n p x
    exact propext (hf (⟨n,p,x⟩,0)).2.symm

/-- Existence of the elementary copy follows from the tests on the code. -/
theorem realize_local (rich : Rich T) {c : M} {q : Code T ℕ}
    (h : LocalTheory T c q) : ∃ f, ClassModel T c f ∧ diagram T f = q := by
  obtain ⟨f,hf,eq⟩ := local_tuple rich h
  subst q
  refine ⟨f,⟨?_,hf,?_⟩,rfl⟩
  · intro a b hab
    let x : Fin 2 → ℕ := fun j => if j = 0 then a else b
    exact (h.equality x).mp hab
  · intro α _ P hP x hex
    let p : ↥(T.D (Option α)) := ⟨P,hP⟩
    obtain ⟨n,hn⟩ := h.witness α p x ((answer_exists (hf 0) p x).mpr hex)
    exact ⟨n,(answer_plug f p x n).mp hn⟩

/-- A countable model of the induced theory can equivalently be supplied
as just its relational code with the finite tests and witness property. -/
theorem component_iff (rich : Rich T) {i : I} {c : M} (hc : T.tag c = some i)
    (q : Code T ℕ) : (∃ p : Component T i, p.val = q) ↔ LocalTheory T c q := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨f,hf,eq⟩ := realize_component rich hc p
    rw [← eq]
    refine ⟨fun _ => ⟨f,hf.2.1,fun _ _ => Iff.rfl⟩,?_,?_⟩
    · exact fun x => hf.1.eq_iff
    · intro α _ P x h
      obtain ⟨n,hn⟩ := hf.2.2 α P.val P.property x ((answer_exists (hf.2.1 0) P x).mp h)
      exact ⟨n,(answer_plug f P x n).mpr hn⟩
  · intro h
    obtain ⟨f,hf,eq⟩ := realize_local rich h
    exact ⟨⟨q,c,hc,f,hf,eq⟩,rfl⟩

end IU.Ch5

#print axioms IU.Ch5.realize_local
#print axioms IU.Ch5.component_iff
