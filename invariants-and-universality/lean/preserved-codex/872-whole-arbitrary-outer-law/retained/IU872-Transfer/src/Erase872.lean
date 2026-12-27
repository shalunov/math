import Set872

/-! Finitary first-order separation in the pure language of membership.
A formula is indexed by its truth condition in a fixed interpretation.
The two atomic rules use only projected variables and set parameters.
Each quantifier extends the context by exactly one unrestricted variable.
Neither a rule for arbitrary predicates nor an infinitary rule is present. -/
namespace IU872.ZF
universe u
variable {V X Y Z : Type u} [Context V X] [Context V Y] [Context V Z]
variable {E : V → V → Prop}

def Ref (f : X → V) : Prop := Context.name f ∨ ∃ v, f = fun _ => v
theorem Ref.prev {f : X → V} (h : Ref f) : Ref (fun z : X × V => f z.1) := by
  rcases h with h|⟨v,rfl⟩
  · exact .inl (.inr ⟨f,h,rfl⟩)
  · exact .inr ⟨v,rfl⟩
theorem Ref.last : Ref (fun z : X × V => z.2) := .inl (.inl rfl)
theorem Ref.root : Ref (fun z : V => z) := .inl rfl
theorem Ref.param {v : V} : Ref (fun _ : X => v) := .inr ⟨v,rfl⟩

def Rename (V : Type u) [Context V X] [Context V Y] (f : X → Y) :=
  ∀ t : Y → V, Ref t → Ref (fun x => t (f x))
theorem Rename.weaken : Rename V (Prod.fst : X × V → X) := fun _ h => h.prev
theorem Rename.ident : Rename V (id : X → X) := fun _ h => h
theorem Rename.chain {f : X → Y} {g : Y → Z} (hf : Rename V f) (hg : Rename V g) :
    Rename V (fun x => g (f x)) := fun _ h => hf _ (hg _ h)
theorem Rename.add {f : X → Y} {t : X → V} (hf : Rename V f) (ht : Ref t) :
    Rename V (fun x => (f x,t x)) := by
  rintro g ((rfl|⟨a,ha,rfl⟩)|⟨v,rfl⟩)
  · exact ht
  · exact hf _ (.inl ha)
  · exact .param

inductive Pure (E : V → V → Prop) : {X : Type u} → [_inst : Context V X] → (X → Prop) → Prop where
  | mem {X : Type u} [Context V X] {f g : X → V} : Ref f → Ref g → Pure E (fun x => E (f x) (g x))
  | eq {X : Type u} [Context V X] {f g : X → V} : Ref f → Ref g → Pure E (fun x => f x = g x)
  | neg {X : Type u} [Context V X] {p : X → Prop} : Pure E p → Pure E (fun x => ¬ p x)
  | and {X : Type u} [Context V X] {p q : X → Prop} : Pure E p → Pure E q → Pure E (fun x => p x ∧ q x)
  | or {X : Type u} [Context V X] {p q : X → Prop} : Pure E p → Pure E q → Pure E (fun x => p x ∨ q x)
  | imp {X : Type u} [Context V X] {p q : X → Prop} : Pure E p → Pure E q → Pure E (fun x => p x → q x)
  | iff {X : Type u} [Context V X] {p q : X → Prop} : Pure E p → Pure E q → Pure E (fun x => p x ↔ q x)
  | ex {X : Type u} [Context V X] {p : X → V → Prop} : Pure E (fun z : X × V => p z.1 z.2) → Pure E (fun x => ∃ y, p x y)
  | all {X : Type u} [Context V X] {p : X → V → Prop} : Pure E (fun z : X × V => p z.1 z.2) → Pure E (fun x => ∀ y, p x y)

theorem Pure.rename {p : X → Prop} (h : Pure E p) {f : Y → X} (r : Rename V f) :
    Pure E (fun y => p (f y)) := by
  induction h generalizing Y with
  | mem a b => exact .mem (r _ a) (r _ b)
  | eq a b => exact .eq (r _ a) (r _ b)
  | neg _ i => exact .neg (i r)
  | and _ _ i j => exact .and (i r) (j r)
  | or _ _ i j => exact .or (i r) (j r)
  | imp _ _ i j => exact .imp (i r) (j r)
  | iff _ _ i j => exact .iff (i r) (j r)
  | ex _ i => exact .ex (i ((Rename.weaken.chain r).add .last))
  | all _ i => exact .all (i ((Rename.weaken.chain r).add .last))

theorem Pure.change {p q : X → Prop} (h : Pure E p) (e : ∀ x, p x ↔ q x) : Pure E q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

/-- A term must have a pure graph under every renaming. -/
def Describes (E : V → V → Prop) (f : X → V) :=
  ∀ {Y : Type u} [Context V Y] {r : Y → X}, Rename V r →
    ∀ {t : Y → V}, Ref t → Pure E (fun y => t y = f (r y))

theorem Describes.rename {f : X → V} (h : Describes E f) {r : Y → X} (hr : Rename V r) :
    Describes E (fun y => f (r y)) := by
  intro _ _ _ h' _ ht
  exact h (h'.chain hr) ht

theorem Describes.bind {f : X → V} (h : Describes E f) (p : X → V → Prop)
    (hp : Pure E (fun z : X × V => p z.1 z.2)) : Pure E (fun x => p x (f x)) := by
  have a : Pure E (fun x => ∃ y, y = f x ∧ p x y) :=
    .ex (.and (h Rename.weaken .last) hp)
  exact a.change fun _ => ⟨fun ⟨_,e,hp'⟩ => e ▸ hp',fun ht => ⟨_,rfl,ht⟩⟩

theorem Describes.bind₂ {f g : X → V} (a : Describes E f) (b : Describes E g)
    (p : X → V → V → Prop) (hp : Pure E (fun z : (X × V) × V => p z.1.1 z.1.2 z.2)) :
    Pure E (fun x => p x (f x) (g x)) :=
  a.bind (fun x y => p x y (g x)) (Describes.bind (b.rename Rename.weaken) (fun (z : X × V) w => p z.1 z.2 w) hp)

structure Correct (M : Ops V) : Prop where
  ext : ∀ {x y}, (∀ z, M.E z x ↔ M.E z y) → x = y
  pair : ∀ {x y z}, M.E z (M.pair x y) ↔ z = x ∨ z = y
  union : ∀ {x z}, M.E z (M.union x) ↔ ∃ y, M.E y x ∧ M.E z y
  pow : ∀ {x z}, M.E z (M.pow x) ↔ M.Sub z x

variable {M : Ops V}
namespace Correct
variable (H : Correct M)
include H

theorem ext_iff {x y} : x = y ↔ ∀ z, M.E z x ↔ M.E z y :=
  ⟨fun e => e ▸ fun _ => Iff.rfl,H.ext⟩

theorem term {f : X → V} (h : M.Term f) : Describes M.E f := by
  induction h with
  | c => intro _ _ _ _ _ ht; exact .eq ht .param
  | root => intro _ _ _ r _ ht; exact .eq ht (r _ .root)
  | last => intro _ _ _ r _ ht; exact .eq ht (r _ .last)
  | prev _ i => exact i.rename Rename.weaken
  | pair _ _ i j =>
    intro Y _ r hr t ht
    refine Describes.bind₂ (i.rename hr) (j.rename hr) (fun z a b => t z = M.pair a b) ?_
    have e : Pure M.E (fun z : (Y × V) × V =>
        ∀ w, M.E w (t z.1.1) ↔ w = z.1.2 ∨ w = z.2) :=
      .all (.iff (.mem .last ht.prev.prev.prev)
        (.or (.eq .last (.prev (.prev .last))) (.eq .last (.prev .last))))
    exact e.change fun _ => by rw [H.ext_iff]; simp only [H.pair]
  | union _ i =>
    intro Y _ r hr t ht
    refine Describes.bind (i.rename hr) (fun z a => t z = M.union a) ?_
    have e : Pure M.E (fun z : Y × V =>
        ∀ w, M.E w (t z.1) ↔ ∃ u, M.E u z.2 ∧ M.E w u) :=
      .all (.iff (.mem .last ht.prev.prev)
        (.ex (.and (.mem .last (.prev (.prev .last))) (.mem (.prev .last) .last))))
    exact e.change fun _ => by rw [H.ext_iff]; simp only [H.union]
  | pow _ i =>
    intro Y _ r hr t ht
    refine Describes.bind (i.rename hr) (fun z a => t z = M.pow a) ?_
    have e : Pure M.E (fun z : Y × V =>
        ∀ w, M.E w (t z.1) ↔ ∀ u, M.E u w → M.E u z.2) :=
      .all (.iff (.mem .last ht.prev.prev)
        (.all (.imp (.mem .last (.prev .last)) (.mem .last (.prev (.prev .last))))))
    exact e.change fun _ => by rw [H.ext_iff]; simp only [H.pow,Ops.Sub]

/-- Eliminate all extended term constructors and the graph substitution rule. -/
theorem erase {p : X → Prop} (h : M.FO p) : Pure M.E p := by
  induction h with
  | mem a b =>
    exact Describes.bind₂ (H.term a) (H.term b) (fun _ x y => M.E x y)
      (.mem (.prev .last) .last)
  | eq a b =>
    exact Describes.bind₂ (H.term a) (H.term b) (fun _ x y => x = y)
      (.eq (.prev .last) .last)
  | neg _ i => exact .neg i
  | and _ _ i j => exact .and i j
  | or _ _ i j => exact .or i j
  | imp _ _ i j => exact .imp i j
  | iff _ _ i j => exact .iff i j
  | ex _ i => exact .ex i
  | all _ i => exact .all i
  | @subst₂ X _ p f g _ a b i =>
    have r : Rename V (fun z : (X × V) × V => z.1.2) := by
      rintro t (rfl|⟨v,rfl⟩)
      · exact .prev .last
      · exact .param
    exact Describes.bind₂ (H.term a) (H.term b) (fun _ => p) (i.rename (r.add .last))
end Correct
end IU872.ZF
