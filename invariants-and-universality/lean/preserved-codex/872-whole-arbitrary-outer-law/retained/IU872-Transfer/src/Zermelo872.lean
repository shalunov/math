import Erase872

/-!
The input language has equality, membership, individual parameters, the
usual finite Boolean connectives and quantifiers. A context X starts at
one set variable and extends by product with V. Ref restricts a leaf of
the syntax tree to a bound variable or a constant. A formula can be
evaluated in any binary relation on V.
-/
namespace IU872.ZF
universe u
variable {V X : Type u} [Context V X] {E : V → V → Prop}

abbrev Leaf (V X : Type u) [Context V X] := {t : X → V // Ref t}

inductive Formula (V : Type u) : (X : Type u) → [_inst : Context V X] → Type (u+1) where
  | mem {X : Type u} [Context V X] : Leaf V X → Leaf V X → Formula V X
  | eq {X : Type u} [Context V X] : Leaf V X → Leaf V X → Formula V X
  | neg {X : Type u} [Context V X] : Formula V X → Formula V X
  | and {X : Type u} [Context V X] : Formula V X → Formula V X → Formula V X
  | or {X : Type u} [Context V X] : Formula V X → Formula V X → Formula V X
  | imp {X : Type u} [Context V X] : Formula V X → Formula V X → Formula V X
  | iff {X : Type u} [Context V X] : Formula V X → Formula V X → Formula V X
  | ex {X : Type u} [Context V X] : Formula V (X × V) → Formula V X
  | all {X : Type u} [Context V X] : Formula V (X × V) → Formula V X

def Formula.holds (E : V → V → Prop) {X : Type u} [Context V X] :
    Formula V X → X → Prop
  | .mem a b, x => E (a.val x) (b.val x)
  | .eq a b, x => a.val x = b.val x
  | .neg p, x => ¬ p.holds E x
  | .and p q, x => p.holds E x ∧ q.holds E x
  | .or p q, x => p.holds E x ∨ q.holds E x
  | .imp p q, x => p.holds E x → q.holds E x
  | .iff p q, x => p.holds E x ↔ q.holds E x
  | .ex p, x => ∃ y, p.holds E (x,y)
  | .all p, x => ∀ y, p.holds E (x,y)

theorem Pure.code {p : X → Prop} (h : Pure E p) :
    ∃ φ : Formula V X, ∀ x, φ.holds E x ↔ p x := by
  induction h with
  | mem a b => exact ⟨.mem ⟨_,a⟩ ⟨_,b⟩,fun _ => Iff.rfl⟩
  | eq a b => exact ⟨.eq ⟨_,a⟩ ⟨_,b⟩,fun _ => Iff.rfl⟩
  | neg _ i =>
    obtain ⟨p,hp⟩ := i
    exact ⟨.neg p,fun x => not_congr (hp x)⟩
  | and _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.and p q,fun x => and_congr (hp x) (hq x)⟩
  | or _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.or p q,fun x => or_congr (hp x) (hq x)⟩
  | imp _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.imp p q,fun x => imp_congr (hp x) (hq x)⟩
  | iff _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.iff p q,fun x => iff_congr (hp x) (hq x)⟩
  | ex _ i =>
    obtain ⟨p,hp⟩ := i
    exact ⟨.ex p,fun x => exists_congr fun y => hp (x,y)⟩
  | all _ i =>
    obtain ⟨p,hp⟩ := i
    exact ⟨.all p,fun x => forall_congr' fun y => hp (x,y)⟩

/-- The Zermelo axioms used below. Infinity includes the empty set. -/
structure Zermelo (E : V → V → Prop) : Prop where
  ext : ∀ {x y}, (∀ z, E z x ↔ E z y) → x = y
  pair : ∀ x y, ∃ a, ∀ z, E z a ↔ z = x ∨ z = y
  union : ∀ x, ∃ a, ∀ z, E z a ↔ ∃ y, E y x ∧ E z y
  power : ∀ x, ∃ a, ∀ z, E z a ↔ ∀ w, E w z → E w x
  infinity : ∃ z i, (∀ x, ¬ E x z) ∧ E z i ∧ ∀ x, E x i →
    ∃ y, E y i ∧ ∀ w, E w y ↔ E w x ∨ w = x
  foundation : ∀ {a}, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  sep : ∀ (a : V) (φ : Formula V V), ∃ b, ∀ z, E z b ↔ E z a ∧ φ.holds E z

structure SetTheory (E : V → V → Prop) : Prop extends Zermelo E where
  replace : ∀ (a : V) (φ : Formula V (V × V)),
    (∀ x, E x a → ∃ y, φ.holds E (x,y) ∧ ∀ z, φ.holds E (x,z) → z = y) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ φ.holds E (x,y)

namespace Zermelo
variable (Z : Zermelo E)
noncomputable def zero := Z.infinity.choose
noncomputable def initial := Z.infinity.choose_spec.choose

noncomputable def opsAt (n : V) : Ops V where
  E := E
  pair x y := (Z.pair x y).choose
  union x := (Z.union x).choose
  pow x := (Z.power x).choose
  zero := Z.zero
  N := n

theorem correct (n : V) : Correct (Z.opsAt n) where
  ext := Z.ext
  pair {x y z} := (Z.pair x y).choose_spec z
  union {x z} := (Z.union x).choose_spec z
  pow {x z} := (Z.power x).choose_spec z

theorem separate (n a : V) (p : V → Prop) (hp : (Z.opsAt n).FO p) :
    ∃ b, ∀ z, E z b ↔ E z a ∧ p z := by
  obtain ⟨φ,e⟩ := ((Z.correct n).erase hp).code
  obtain ⟨b,r⟩ := Z.sep a φ
  exact ⟨b,fun z => (r z).trans (and_congr Iff.rfl (e z))⟩

theorem initial_ind : (Z.opsAt Z.zero).Ind Z.initial := by
  let M := Z.opsAt Z.zero
  have h := Z.correct Z.zero
  have i := Z.infinity.choose_spec.choose_spec
  refine ⟨i.2.1,fun n hn => ?_⟩
  obtain ⟨y,hy,t⟩ := i.2.2 n hn
  suffices e : M.succ n = y from e.symm ▸ hy
  apply h.ext
  intro w
  change M.E w (M.succ n) ↔ E w y
  rw [t w,Ops.succ,h.union]
  constructor
  · rintro ⟨a,ha,hw⟩
    rcases h.pair.mp ha with rfl|rfl
    · exact .inl hw
    · exact .inr ((h.pair.mp hw).elim id id)
  · rintro (hw|rfl)
    · exact ⟨_,h.pair.mpr (.inl rfl),hw⟩
    · exact ⟨_,h.pair.mpr (.inr rfl),h.pair.mpr (.inl rfl)⟩

theorem omega_exists : ∃ n, (Z.opsAt n).Ind n ∧
    ∀ a, (Z.opsAt n).Ind a → (Z.opsAt n).Sub n a := by
  let M := Z.opsAt Z.zero
  obtain ⟨n,hn⟩ := Z.separate Z.zero Z.initial
    (fun x => ∀ a, M.Ind a → E x a) (by change M.FO (fun x => ∀ a, M.Ind a → M.E x a); zf_form)
  refine ⟨n,⟨?_,?_⟩,fun a ha x hx => ((hn x).mp hx).2 a ha⟩
  · exact (hn _).mpr ⟨Z.initial_ind.1,fun _ ha => ha.1⟩
  · intro x hx
    obtain ⟨hi,hl⟩ := (hn x).mp hx
    exact (hn _).mpr ⟨Z.initial_ind.2 _ hi,fun a ha => ha.2 _ (hl a ha)⟩

noncomputable def ops := Z.opsAt Z.omega_exists.choose

theorem model : Z.ops.Model where
  ext := Z.ext
  pair := (Z.correct _).pair
  union := (Z.correct _).union
  pow := (Z.correct _).pow
  empty {x} := Z.infinity.choose_spec.choose_spec.1 x
  ind := Z.omega_exists.choose_spec.1
  least {a} := Z.omega_exists.choose_spec.2 a
  foundation := Z.foundation
  sep := Z.separate _

end Zermelo
end IU872.ZF
