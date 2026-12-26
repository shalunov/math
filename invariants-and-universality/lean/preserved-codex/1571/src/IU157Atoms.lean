module
public import IU157Glue

/-! Finite colors are the truth values of the atomic equations occurring in
a test. Matching precisely these colors also preserves negations. -/
@[expose] public section
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

variable {L : Language.{u,u}} {α : Type} {M B : Type u}

abbrev Equations (L : Language.{u,u}) (α : Type) := Finset (L.Term α × L.Term α)

def color [L.Structure M] (S : Equations L α) (x : α → M) : S → Prop :=
  fun e => e.val.1.realize x = e.val.2.realize x

def Reads (S : Equations L α) (φ : L.Formula α) : Prop :=
  ∀ {M N : Type u} [L.Structure M] [L.Structure N] {x : α → M} {y : α → N},
    color S x = color S y → (φ.Realize x ↔ φ.Realize y)

theorem Reads.mono {S T : Equations L α} {φ : L.Formula α} (h : Reads S φ)
    (e : S ⊆ T) : Reads T φ := by
  intro M N _ _ x y hxy
  apply h
  funext i
  exact congrFun hxy ⟨i.val,e i.property⟩

theorem finite_atoms [L.IsAlgebraic] {φ : L.Formula α} (h : φ.IsQF) :
    ∃ S : Equations L α, Reads S φ := by
  classical
  induction h with
  | falsum => exact ⟨∅,fun _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | rel r => exact isEmptyElim r
    | equal t w =>
      let r : α ⊕ Fin 0 → α := Sum.elim id Fin.elim0
      refine ⟨{(t.relabel r, w.relabel r)},?_⟩
      intro M N _ _ x y hxy
      have e := congrFun hxy ⟨_,Finset.mem_singleton_self _⟩
      have er {A : Type u} (v : α → A) : v ∘ r = Sum.elim v default := by
        funext i
        cases i with
        | inl => rfl
        | inr j => exact Fin.elim0 j
      have he : (t.relabel r).realize x = (w.relabel r).realize x ↔
        (t.relabel r).realize y = (w.relabel r).realize y := Iff.of_eq e
      simpa only [Term.realize_relabel,er,Formula.Realize,BoundedFormula.realize_bdEqual] using he
  | imp _ _ ih jh =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT⟩ := jh
    refine ⟨S ∪ T,?_⟩
    intro M N _ _ x y e
    exact imp_congr ((hS.mono Finset.subset_union_left) e)
      ((hT.mono Finset.subset_union_right) e)

/-- The two coordinates use the same quotient of the cube of M. -/
structure Mixer (L : Language.{u,u}) (M B : Type u)
    [L.Structure M] [L.Structure (B × B)] where
  R : M → M → M → M → Prop
  q : M → M → M → B
  patch : Patch R q
  rect : ∀ {n} (f : L.Functions n) (x y z w : Fin n → M),
    (∀ i, R (x i) (y i) (z i) (w i)) →
    R (funMap f x) (funMap f y) (funMap f z) (funMap f w)
  mix : ∀ {n} (f : L.Functions n) (x y z a b c : Fin n → M),
    funMap f (fun i => (q (x i) (y i) (z i), q (a i) (b i) (c i))) =
      (q (funMap f x) (funMap f y) (funMap f z), q (funMap f a) (funMap f b) (funMap f c))

def CanMix (C : Class L) : Prop :=
  ∀ (M : Type u) [s : L.Structure M], C M s →
    ∃ (B : Type u) (t : L.Structure (B × B)), letI := t
      C (B × B) t ∧ Nonempty (Mixer L M B)

namespace Mixer
variable [L.Structure M] [L.Structure (B × B)] (m : Mixer L M B)

def join (x y z a b c : α → M) : α → B × B :=
  fun i => (m.q (x i) (y i) (z i), m.q (a i) (b i) (c i))

theorem term_join (t : L.Term α) (x y z a b c : α → M) :
    t.realize (m.join x y z a b c) =
      (m.q (t.realize x) (t.realize y) (t.realize z),
       m.q (t.realize a) (t.realize b) (t.realize c)) := by
  induction t with
  | var => rfl
  | func f v ih =>
    simp only [Term.realize_func,ih]
    exact m.mix f _ _ _ _ _ _

theorem term_rect (t : L.Term α) (x y z w : α → M)
    (h : ∀ i, m.R (x i) (y i) (z i) (w i)) :
    m.R (t.realize x) (t.realize y) (t.realize z) (t.realize w) := by
  induction t with
  | var i => exact h i
  | func f v ih => exact m.rect f _ _ _ _ ih

variable (S : Equations L α)

def Corner (p x : α → M) : Prop :=
  ∃ y z w : α → M, color S p = color S y ∧ color S p = color S z ∧ color S p = color S w ∧
    ∀ i, m.R (x i) (y i) (z i) (w i)

def Good (p x y z : α → M) : Prop :=
  (color S p = color S x ∧ color S p = color S y ∧ color S p = color S z) ∨
  (x = z ∧ y = p ∧ m.Corner S p x) ∨ (y = z ∧ x = p ∧ m.Corner S p y)

def ReadsBack (p x y z : α → M) : Prop :=
  (x = z ∧ y = p) ∨ (y = z ∧ x = p)

variable {S} {p x y z a b c : α → M}

theorem good_eq (h : m.Good S p x y z) (e : S) (hp : color S p e) :
    m.q (e.val.1.realize x) (e.val.1.realize y) (e.val.1.realize z) =
    m.q (e.val.2.realize x) (e.val.2.realize y) (e.val.2.realize z) := by
  have eqn {r : α → M} (hr : color S p = color S r) :
      e.val.1.realize r = e.val.2.realize r := Eq.mp (congrFun hr e) hp
  have cancel {u : α → M} (hu : m.Corner S p u) (v : M) :
      (m.q (e.val.1.realize u) v (e.val.1.realize u) =
       m.q (e.val.2.realize u) v (e.val.2.realize u)) ∧
      (m.q v (e.val.1.realize u) (e.val.1.realize u) =
       m.q v (e.val.2.realize u) (e.val.2.realize u)) := by
    obtain ⟨r,s,t,hr,hs,ht,hh⟩ := hu
    have h₁ := m.term_rect e.val.1 u r s t hh
    rw [eqn hr,eqn hs,eqn ht] at h₁
    exact m.patch.cancel h₁ (m.term_rect e.val.2 u r s t hh)
  rcases h with ⟨hx,hy,hz⟩ | ⟨rfl,rfl,hx⟩ | ⟨rfl,rfl,hy⟩
  · rw [eqn hx,eqn hy,eqn hz]
  · rw [eqn rfl]
    exact (cancel hx _).1
  · rw [eqn rfl]
    exact (cancel hy _).2

theorem join_color (h : m.Good S p x y z) (k : m.Good S p a b c)
    (back : ReadsBack p x y z ∨ ReadsBack p a b c) :
    color S p = color S (m.join x y z a b c) := by
  funext e
  apply propext
  change color S p e ↔ e.val.1.realize (m.join x y z a b c) =
    e.val.2.realize (m.join x y z a b c)
  rw [m.term_join,m.term_join,Prod.mk.injEq]
  refine ⟨fun hp => ⟨m.good_eq h e hp,m.good_eq k e hp⟩,?_⟩
  rintro ⟨h₁,h₂⟩
  rcases back with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact m.patch.separate.2 h₁
  · exact m.patch.separate.1 h₁
  · exact m.patch.separate.2 h₂
  · exact m.patch.separate.1 h₂

end Mixer
#print axioms finite_atoms
#print axioms Mixer.join_color
end IU.Root.Ch17.JointGroups.Boundary.Olive
