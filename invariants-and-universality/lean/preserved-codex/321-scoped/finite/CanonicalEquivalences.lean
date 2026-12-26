import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Set
import Mathlib.Data.Set.Countable
import Mathlib.Order.Hom.Lattice
import Mathlib.Basic.Finite.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Discrete

/-!
# Canonical equivalences, §3.2.1
Source  shalunov/math @ c3fe73de6e75d6969a735536f65404cdfa5ae9a3
invariants-and-universality/Source/Canonical-Equivalences.tex L203–257
Git blob 1d028a0c2a0ed9245c28009f3adf898ee71ba9a0

The finite construction, realization, classification for shape-invariant comparisons,
and converse are proved below. The reduction for arbitrary Borel comparisons
takes the distinct-input binary part of the earlier one-copy theorem as an explicit
hypothesis (CE.ColorCopy). No AD interpretation or fifteen-rule count is claimed.
-/

set_option autoImplicit false

/-! Canonical equivalences, finite incidence and joint shapes (L47–52, 201, 220–227).
    The map index and arity are retained even when the column families coincide. -/
namespace CE

structure Shape (Tag : Type) where
  tag : Tag
  arity : ℕ
  cols : Set (Set (Fin arity))
  bot_mem : ∅ ∈ cols
  top_mem : Set.univ ∈ cols
  meet_mem : ∀ {a b}, a ∈ cols → b ∈ cols → a ∩ b ∈ cols

variable {Tag : Type} (A : Shape Tag)

abbrev Shape.E := {a // a ∈ A.cols}

instance : Bot A.E := ⟨⟨∅, A.bot_mem⟩⟩
instance : Top A.E := ⟨⟨Set.univ, A.top_mem⟩⟩
instance : Min A.E := ⟨fun a b => ⟨a.val ∩ b.val, A.meet_mem a.property b.property⟩⟩

structure J (B : Shape Tag) where
  rel : A.E → B.E → Prop
  left : ∀ a, ∃ b, rel a b
  right : ∀ b, ∃ a, rel a b
  bot : rel ⊥ ⊥
  top : rel ⊤ ⊤
  meet : ∀ {a b a' b'}, rel a b → rel a' b' → rel (a ⊓ a') (b ⊓ b')

namespace J

def id : J A A where
  rel := Eq
  left a := ⟨a, rfl⟩
  right a := ⟨a, rfl⟩
  bot := rfl
  top := rfl
  meet h k := congrArg₂ (· ⊓ ·) h k

variable {A} {B D : Shape Tag}

theorem ext {R S : J A B} (h : ∀ a b, R.rel a b ↔ S.rel a b) : R = S := by
  have e : R.rel = S.rel := funext fun a => funext fun b => propext (h a b)
  cases R
  cases S
  cases e
  rfl

instance : Finite (J A B) :=
  Finite.of_injective rel fun _ _ h => ext fun a b => by rw [h]

def conv (R : J A B) : J B A where
  rel b a := R.rel a b
  left := R.right
  right := R.left
  bot := R.bot
  top := R.top
  meet := R.meet

def comp (R : J A B) (S : J B D) : J A D where
  rel a d := ∃ b, R.rel a b ∧ S.rel b d
  left a := by
    obtain ⟨b, h⟩ := R.left a
    obtain ⟨d, k⟩ := S.left b
    exact ⟨d, b, h, k⟩
  right d := by
    obtain ⟨b, k⟩ := S.right d
    obtain ⟨a, h⟩ := R.right b
    exact ⟨a, b, h, k⟩
  bot := ⟨⊥, R.bot, S.bot⟩
  top := ⟨⊤, R.top, S.top⟩
  meet := by
    rintro _ _ _ _ ⟨b, h, k⟩ ⟨b', h', k'⟩
    exact ⟨b ⊓ b', R.meet h h', S.meet k k'⟩

end J

structure Rule (Tag : Type) where
  ok : {A B : Shape Tag} → J A B → Prop
  id : ∀ A, ok (J.id A)
  conv : ∀ {A B} {R : J A B}, ok R → ok R.conv
  comp : ∀ {A B D} {R : J A B} {S : J B D}, ok R → ok S → ok (R.comp S)

end CE

/-! L229–239. Powers use relational composition with exponent zero the diagonal.
    Candidates can even be nonsymmetric reflexive transitive relations. -/
namespace CE
noncomputable section
variable {Tag : Type} {A : Shape Tag}
namespace J

def Diag (R : J A A) := ∀ a, R.rel a a
def Chain (R : J A A) := ∀ ⦃a b c⦄, R.rel a b → R.rel b c → R.rel a c

def power (R : J A A) : ℕ → J A A :=
  Nat.rec (motive := fun _ => J A A) (id A) (fun _ P => P.comp R)

variable {R : J A A}

theorem grows (d : R.Diag) {n m : ℕ} (h : n ≤ m) {a b : A.E}
    (p : (R.power n).rel a b) : (R.power m).rel a b := by
  induction m, h using Nat.le_induction with
  | base => exact p
  | succ _ _ ih => exact ⟨b, ih, d b⟩

theorem stable_exists (d : R.Diag) : ∃ n, R.power n = R.power (n+1) := by
  have step (n m : ℕ) (lt : n < m) (e : R.power n = R.power m) :
      R.power n = R.power (n+1) := by
    refine ext fun _ _ => ⟨grows d (Nat.le_succ n), fun h => ?_⟩
    rw [e]
    exact grows d lt h
  obtain ⟨n, m, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite R.power
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact ⟨n, step n m h eq⟩
  · exact ⟨m, step m n h eq.symm⟩

theorem stable_tail {n : ℕ} (h : R.power n = R.power (n+1)) (k : ℕ) :
    R.power (n+k) = R.power n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (R.power (n+k)).comp R = _
    rw [ih]
    exact h.symm

theorem concatenate (n m : ℕ) {a b c : A.E}
    (p : (R.power n).rel a b) (q : (R.power m).rel b c) : (R.power (n+m)).rel a c := by
  induction m generalizing c with
  | zero =>
    change b = c at q
    exact q ▸ p
  | succ m ih =>
    obtain ⟨u, s, t⟩ := q
    exact ⟨u, ih s, t⟩

theorem power_ok (F : Rule Tag) (h : F.ok R) (n : ℕ) : F.ok (R.power n) := by
  induction n with
  | zero => exact F.id A
  | succ _ ih => exact F.comp ih h

def close (R : J A A) (d : R.Diag) := R.power (stable_exists d).choose

theorem close_diag (d : R.Diag) : (R.close d).Diag :=
  fun _ => grows d (Nat.zero_le _) rfl

theorem close_chain (d : R.Diag) : (R.close d).Chain := by
  intro a b c p q
  let n := (stable_exists d).choose
  have t := concatenate (R := R) n n p q
  rw [stable_tail (stable_exists d).choose_spec] at t
  exact t

theorem close_contains (d : R.Diag) {a b} (p : R.rel a b) : (R.close d).rel a b := by
  let n := (stable_exists d).choose
  change (R.power n).rel a b
  rw [(stable_exists d).choose_spec]
  exact ⟨a, close_diag d a, p⟩

end J

namespace Rule
variable (F : Rule Tag) (A : Shape Tag)

abbrev Candidate := {R : J A A // F.ok R ∧ R.Diag ∧ R.Chain}

def factors := (Finite.exists_univ_list (F.Candidate A)).choose

def product : List (F.Candidate A) → J A A :=
  List.foldr (fun r P => r.val.comp P) (J.id A)

theorem product_ok (l : List (F.Candidate A)) : F.ok (F.product A l) := by
  induction l with
  | nil => exact F.id A
  | cons r _ ih => exact F.comp r.property.1 ih

theorem product_diag (l : List (F.Candidate A)) : (F.product A l).Diag := by
  induction l with
  | nil => exact fun _ => rfl
  | cons r _ ih => exact fun a => ⟨a, r.property.2.1 a, ih a⟩

theorem product_contains (l : List (F.Candidate A)) (r : F.Candidate A)
    (h : r ∈ l) {a b} (p : r.val.rel a b) : (F.product A l).rel a b := by
  induction l with
  | nil => cases h
  | cons s l ih =>
    rcases List.mem_cons.mp h with hr | hr
    · subst s
      exact ⟨b, p, F.product_diag A l b⟩
    · exact ⟨a, s.property.2.1 a, ih hr⟩

def theta := (F.product A (F.factors A)).close (F.product_diag A _)

theorem theta_ok : F.ok (F.theta A) := J.power_ok F (F.product_ok A _) _

theorem refl : (F.theta A).Diag := J.close_diag _
theorem trans : (F.theta A).Chain := J.close_chain _

variable {A}

theorem greatest {R : J A A} (h : F.ok R) (d : R.Diag) (t : R.Chain)
    {a b} (p : R.rel a b) : (F.theta A).rel a b :=
  J.close_contains _ (F.product_contains A _ ⟨R, h, d, t⟩
    ((Finite.exists_univ_list (F.Candidate A)).choose_spec.2 _) p)

theorem symm {a b} (p : (F.theta A).rel a b) : (F.theta A).rel b a :=
  F.greatest (F.conv (F.theta_ok A)) (F.refl A) (fun _ _ _ h k => F.trans A k h) p

theorem equivalence : Equivalence (F.theta A).rel :=
  ⟨F.refl A, F.symm, fun h k => F.trans A h k⟩

theorem dominates {R : J A A} (h : F.ok R) (d : R.Diag)
    {a b} (p : R.rel a b) : (F.theta A).rel a b :=
  F.greatest (R := R.close d) (J.power_ok F h _) (J.close_diag d) (J.close_chain d)
    (J.close_contains d p)

/-- Least upper bound even among external preorders. -/
theorem join_le (U : A.E → A.E → Prop) (d : ∀ a, U a a)
    (t : ∀ {a b c}, U a b → U b c → U a c)
    (hu : ∀ r : F.Candidate A, ∀ a b, r.val.rel a b → U a b)
    {a b} (p : (F.theta A).rel a b) : U a b := by
  have hp (l : List (F.Candidate A)) : ∀ x y, (F.product A l).rel x y → U x y := by
    induction l with
    | nil =>
      intro x y e
      change x = y at e
      exact e ▸ d x
    | cons r l ih =>
      rintro x y ⟨z, hx, hy⟩
      exact t (hu r x z hx) (ih z y hy)
  have hk (n : ℕ) : ∀ x y, ((F.product A (F.factors A)).power n).rel x y → U x y := by
    induction n with
    | zero =>
      intro x y e
      change x = y at e
      exact e ▸ d x
    | succ _ ih =>
      rintro x y ⟨z, hx, hy⟩
      exact t (ih x z hx) (hp _ z y hy)
  exact hk _ a b p

end Rule
end
end CE

/-! Finite bounded meet quotients and their isomorphisms.
The order is characterized by u ⊓ v = u. All laws descend from intersection. -/
namespace CE
variable {Tag : Type} {A B D : Shape Tag}

structure Obj (A : Shape Tag) where
  Q : Type
  inf : Min Q
  bot : Bot Q
  top : Top Q
  q : A.E → Q
  onto : Function.Surjective q
  map_inf : ∀ a b, q (a ⊓ b) = q a ⊓ q b
  map_bot : q ⊥ = ⊥
  map_top : q ⊤ = ⊤

attribute [instance] Obj.inf Obj.bot Obj.top

namespace Obj

variable (M : Obj A)

instance : Finite M.Q := Finite.of_surjective M.q M.onto

theorem laws :
    (∀ x : M.Q, x ⊓ x = x) ∧ (∀ x y : M.Q, x ⊓ y = y ⊓ x) ∧
    (∀ x y z : M.Q, (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)) ∧
    (∀ x : M.Q, ⊥ ⊓ x = ⊥) ∧ (∀ x : M.Q, x ⊓ ⊤ = x) := by
  refine ⟨M.onto.forall.mpr ?_, M.onto.forall₂.mpr ?_, M.onto.forall₂.mpr ?_,
    M.onto.forall.mpr ?_, M.onto.forall.mpr ?_⟩
  · intro x
    rw [← M.map_inf]
    exact congrArg M.q (Subtype.ext (Set.inter_self _))
  · intro x y
    rw [← M.map_inf, ← M.map_inf]
    exact congrArg M.q (Subtype.ext (Set.inter_comm _ _))
  · intro x y
    refine M.onto.forall.mpr ?_
    intro z
    simp only [← M.map_inf]
    exact congrArg M.q (Subtype.ext (Set.inter_assoc _ _ _))
  · intro x
    rw [← M.map_bot, ← M.map_inf]
    exact congrArg M.q (Subtype.ext (Set.empty_inter _))
  · intro x
    rw [← M.map_top, ← M.map_inf]
    exact congrArg M.q (Subtype.ext (Set.inter_univ _))

structure Iso (N : Obj B) where
  e : M.Q ≃ N.Q
  meet : ∀ u v, e (u ⊓ v) = e u ⊓ e v
  bot : e ⊥ = ⊥
  top : e ⊤ = ⊤

namespace Iso

def id : Iso M M := ⟨Equiv.refl _, fun _ _ => rfl, rfl, rfl⟩

variable {M} {N : Obj B} {L : Obj D}

theorem ext {s t : Iso M N} (h : ∀ u, s.e u = t.e u) : s = t := by
  have he := Equiv.ext h
  cases s
  cases t
  cases he
  rfl

instance : Finite (Iso M N) :=
  Finite.of_injective (fun s : Iso M N => (s.e : M.Q → N.Q))
    (fun _ _ h => ext (congrFun h))

def inv (s : Iso M N) : Iso N M where
  e := s.e.symm
  meet u v := s.e.injective (by rw [s.e.apply_symm_apply, s.meet,
    s.e.apply_symm_apply, s.e.apply_symm_apply])
  bot := s.e.injective (by rw [s.e.apply_symm_apply, s.bot])
  top := s.e.injective (by rw [s.e.apply_symm_apply, s.top])

def mul (s : Iso M N) (t : Iso N L) : Iso M L where
  e := s.e.trans t.e
  meet u v := by change t.e (s.e _) = _; rw [s.meet, t.meet]; rfl
  bot := by change t.e (s.e _) = _; rw [s.bot, t.bot]
  top := by change t.e (s.e _) = _; rw [s.top, t.top]

/-- Full preimage on the original tagged carriers. -/
def graph (s : Iso M N) : J A B where
  rel a b := s.e (M.q a) = N.q b
  left a := by
    obtain ⟨b, h⟩ := N.onto (s.e (M.q a))
    exact ⟨b, h.symm⟩
  right b := by
    obtain ⟨a, h⟩ := (s.e.surjective.comp M.onto) (N.q b)
    exact ⟨a, h⟩
  bot := by rw [M.map_bot, s.bot, N.map_bot]
  top := by rw [M.map_top, s.top, N.map_top]
  meet := by
    intro a b c d h k
    rw [M.map_inf, N.map_inf, s.meet, h, k]

theorem graph_conv (s : Iso M N) : s.inv.graph = s.graph.conv :=
  J.ext fun _ _ => s.e.symm_apply_eq.trans eq_comm

theorem graph_mul (s : Iso M N) (t : Iso N L) :
    (s.mul t).graph = s.graph.comp t.graph := by
  apply J.ext
  intro a d
  change t.e (s.e (M.q a)) = L.q d ↔ ∃ b, s.e (M.q a) = N.q b ∧ t.e (N.q b) = L.q d
  constructor
  · intro h
    obtain ⟨b, e⟩ := N.onto (s.e (M.q a))
    exact ⟨b, e.symm, by rw [e, h]⟩
  · rintro ⟨b, h, k⟩
    rw [h, k]

theorem same {s t : Iso M N} {R : J A B}
    (hs : ∀ a b, R.rel a b → s.graph.rel a b)
    (ht : ∀ a b, R.rel a b → t.graph.rel a b) : s = t := by
  apply ext
  refine M.onto.forall.mpr ?_
  intro a
  obtain ⟨b, r⟩ := R.left a
  exact (show s.e (M.q a) = N.q b from hs a b r).trans
    (show t.e (M.q a) = N.q b from ht a b r).symm

end Iso
end Obj
end CE

/-! L233–239. Construct the quotient and identify the entire saturated relation. -/
namespace CE.Rule
noncomputable section

variable {Tag : Type} (F : Rule Tag) (A : Shape Tag)

def kernel : Setoid A.E := ⟨(F.theta A).rel, F.equivalence⟩

def obj : Obj A where
  Q := Quotient (F.kernel A)
  inf := ⟨Quotient.lift₂ (fun a b => Quotient.mk (F.kernel A) (a ⊓ b))
    (fun _ _ _ _ h k => Quotient.sound ((F.theta A).meet h k))⟩
  bot := ⟨Quotient.mk (F.kernel A) ⊥⟩
  top := ⟨Quotient.mk (F.kernel A) ⊤⟩
  q := Quotient.mk (F.kernel A)
  onto := Quotient.mk_surjective
  map_inf _ _ := rfl
  map_bot := rfl
  map_top := rfl

variable {A} {B : Shape Tag}

theorem exact_iff {a b : A.E} :
    (F.obj A).q a = (F.obj A).q b ↔ (F.theta A).rel a b :=
  ⟨@Quotient.exact _ (F.kernel A) a b, @Quotient.sound _ (F.kernel A) a b⟩

def sat (R : J A B) := (F.theta A).comp (R.comp (F.theta B))

theorem sat_ok {R : J A B} (h : F.ok R) : F.ok (F.sat R) :=
  F.comp (F.theta_ok A) (F.comp h (F.theta_ok B))

theorem sat_contains {R : J A B} {a b} (p : R.rel a b) : (F.sat R).rel a b :=
  ⟨a, F.refl A a, b, p, F.refl B b⟩

theorem sat_shift {R : J A B} {a a' b b'}
    (u : (F.theta A).rel a' a) (p : (F.sat R).rel a b)
    (v : (F.theta B).rel b b') : (F.sat R).rel a' b' := by
  obtain ⟨x, h, y, r, k⟩ := p
  exact ⟨x, F.trans A u h, y, r, F.trans B k v⟩

/-- Maximality applies after taking powers, without transitivity of P P⁻¹. -/
theorem left_bound {P : J A B} (hp : F.ok P) {a a'}
    (h : (P.comp P.conv).rel a a') : (F.theta A).rel a a' := by
  refine F.dominates (F.comp hp (F.conv hp)) ?_ h
  intro x
  obtain ⟨y, p⟩ := P.left x
  exact ⟨y, p, p⟩

theorem right_bound {P : J A B} (hp : F.ok P) {b b'}
    (h : (P.conv.comp P).rel b b') : (F.theta B).rel b b' :=
  F.left_bound (F.conv hp) h

theorem domain_unique {R : J A B} (h : F.ok R) {a a' b b'}
    (p : (F.sat R).rel a b) (p' : (F.sat R).rel a' b')
    (k : (F.obj B).q b = (F.obj B).q b') : (F.obj A).q a = (F.obj A).q a' :=
  F.exact_iff.mpr (F.left_bound (F.sat_ok h)
    ⟨b', F.sat_shift (F.refl A a) p (F.exact_iff.mp k), p'⟩)

theorem codomain_unique {R : J A B} (h : F.ok R) {a a' b b'}
    (p : (F.sat R).rel a b) (p' : (F.sat R).rel a' b')
    (k : (F.obj A).q a = (F.obj A).q a') : (F.obj B).q b = (F.obj B).q b' :=
  F.exact_iff.mpr (F.right_bound (F.sat_ok h)
    ⟨a, p, F.sat_shift (F.exact_iff.mp k) p' (F.refl B b')⟩)

/-- The raw total relation determines a function on actual quotient classes. -/
theorem map_exists {R : J A B} (h : F.ok R) :
    ∃ g : (F.obj A).Q → (F.obj B).Q,
      ∀ a b, (F.sat R).rel a b ↔ g ((F.obj A).q a) = (F.obj B).q b := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice (F.sat R).left
  let g : (F.obj A).Q → (F.obj B).Q :=
    Quotient.lift (s := F.kernel A) (fun a => (F.obj B).q (s a))
      (fun a a' u => F.codomain_unique h (hs a) (hs a') (F.exact_iff.mpr u))
  refine ⟨g, fun a b => ?_⟩
  change _ ↔ (F.obj B).q (s a) = (F.obj B).q b
  exact ⟨fun p => F.codomain_unique h (hs a) p rfl,
    fun e => F.sat_shift (F.refl A a) (hs a) (F.exact_iff.mp e)⟩

/-- There is a unique bounded meet-isomorphism whose full preimage is P. -/
theorem graph_iso {R : J A B} (h : F.ok R) :
    ∃! s : (F.obj A).Iso (F.obj B), F.sat R = s.graph := by
  obtain ⟨g, hg⟩ := F.map_exists h
  let P := F.sat R
  have inj : Function.Injective g := by
    intro u v e
    obtain ⟨a, rfl⟩ := (F.obj A).onto u
    obtain ⟨a', rfl⟩ := (F.obj A).onto v
    obtain ⟨b, p⟩ := P.left a
    obtain ⟨b', p'⟩ := P.left a'
    exact F.domain_unique h p p' (((hg a b).mp p).symm.trans (e.trans ((hg a' b').mp p')))
  have sur : Function.Surjective g := by
    intro u
    obtain ⟨b, rfl⟩ := (F.obj B).onto u
    obtain ⟨a, p⟩ := P.right b
    exact ⟨_, (hg a b).mp p⟩
  have meet : ∀ x y, g (x ⊓ y) = g x ⊓ g y := by
    refine (F.obj A).onto.forall₂.mpr ?_
    intro a a'
    obtain ⟨b, p⟩ := P.left a
    obtain ⟨b', p'⟩ := P.left a'
    rw [(hg a b).mp p, (hg a' b').mp p', ← (F.obj A).map_inf, ← (F.obj B).map_inf]
    exact (hg _ _).mp (P.meet p p')
  let s : (F.obj A).Iso (F.obj B) :=
    ⟨Equiv.ofBijective g ⟨inj, sur⟩, meet, (hg _ _).mp P.bot, (hg _ _).mp P.top⟩
  have e : F.sat R = s.graph := J.ext hg
  refine ⟨s, e, fun t k => ?_⟩
  exact Obj.Iso.same (R := F.sat R) (by rw [k]; exact fun _ _ p => p)
    (by rw [e]; exact fun _ _ p => p)

end
end CE.Rule

/-! Realization of tagged shapes on countable subsets of Cantor space.
No assumption on the behavior of any answer on a chosen copy is used here. -/
namespace CE

abbrev C := ℕ → Bool

variable {Tag : Type} {A B D : Shape Tag}

/-- An input with *exact* shape A, in column coordinates. -/
structure X (A : Shape Tag) where
  col : C → A.E
  countable : Set.Countable {r | col r ≠ ⊥}
  generated : ∀ (P : A.E → Prop), P ⊥ → P ⊤ →
    (∀ a b, P a → P b → P (a ⊓ b)) → (∀ r, P (col r)) → ∀ a, P a

def X.row (x : X A) (i : Fin A.arity) : Set C := {r | i ∈ (x.col r).val}

theorem X.row_countable (x : X A) (i : Fin A.arity) : (x.row i).Countable := by
  refine x.countable.mono ?_
  intro r hi he
  change i ∈ (x.col r).val at hi
  rw [he] at hi
  exact hi

theorem X.col_eq (x : X A) (r : C) :
    (x.col r).val = {i | r ∈ x.row i} := rfl

/-- The least meet-closed family containing both bounds and all columns. -/
def shape {ι : Type} (s : ι → Set C) : Set (Set ι) :=
  {a | ∀ u : Set (Set ι), ∅ ∈ u → Set.univ ∈ u →
    (∀ i j, i ∈ u → j ∈ u → i ∩ j ∈ u) → (∀ r, {i | r ∈ s i} ∈ u) → a ∈ u}

theorem X.shape_eq (x : X A) : shape x.row = A.cols := by
  apply Set.ext
  intro a
  constructor
  · intro ha
    exact ha A.cols A.bot_mem A.top_mem (fun _ _ => A.meet_mem) (fun r => (x.col r).property)
  · intro ha u hz ht hm hc
    exact x.generated (fun b => b.val ∈ u) hz ht (fun _ _ => hm _ _) hc ⟨a, ha⟩

/-- Recover column coordinates from any tuple of countable sets with the indicated shape. -/
def X.ofRows (s : Fin A.arity → Set C) (hs : ∀ i, (s i).Countable)
    (h : shape s = A.cols) : X A where
  col r := ⟨{i | r ∈ s i}, by
    rw [← h]
    exact fun _ _ _ _ hc => hc r⟩
  countable := by
    apply (Set.countable_iUnion hs).mono
    intro r hr
    by_contra hn
    apply hr
    apply Subtype.ext
    exact Set.eq_empty_of_forall_notMem fun i hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
  generated := by
    intro P hz ht hm hc a
    have ha : a.val ∈ shape s := h.symm ▸ a.property
    let u := Subtype.val '' {b : A.E | P b}
    have hu : ∀ i j, i ∈ u → j ∈ u → i ∩ j ∈ u := by
      rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      exact ⟨i ⊓ j, hm _ _ hi hj, rfl⟩
    obtain ⟨b, hb, he⟩ := ha u ⟨⊥, hz, rfl⟩ ⟨⊤, ht, rfl⟩ hu (fun r => ⟨_, hc r, rfl⟩)
    exact (show b = a from Subtype.ext he) ▸ (show P b from hb)

theorem X.row_ofRows (s : Fin A.arity → Set C) (hs : ∀ i, (s i).Countable)
    (h : shape s = A.cols) : (X.ofRows (A := A) s hs h).row = s := rfl

theorem X.ofRows_row (x : X A) :
    X.ofRows (A := A) x.row x.row_countable x.shape_eq = x := rfl

/-- The actual tagged shape and its input, with no prescribed column family. -/
def tagged (t : Tag) {n : ℕ} (s : Fin n → Set C) : Shape Tag where
  tag := t
  arity := n
  cols := shape s
  bot_mem := fun _ hz _ _ _ => hz
  top_mem := fun _ _ ht _ _ => ht
  meet_mem := fun ha hb u hz ht hm hc => hm _ _ (ha u hz ht hm hc) (hb u hz ht hm hc)

def rows (t : Tag) {n : ℕ} (s : Fin n → Set C) (hs : ∀ i, (s i).Countable) :
    X (tagged t s) := X.ofRows (A := tagged t s) s hs rfl

/-- Generate the joint shape with simultaneous meets, including empty and full pairs. -/
inductive PairCol (x : X A) (y : X B) : A.E → B.E → Prop
  | actual (r : C) : PairCol x y (x.col r) (y.col r)
  | bot : PairCol x y ⊥ ⊥
  | top : PairCol x y ⊤ ⊤
  | meet {a b a' b'} : PairCol x y a b → PairCol x y a' b' → PairCol x y (a ⊓ a') (b ⊓ b')

def joint (x : X A) (y : X B) : J A B where
  rel := PairCol x y
  left := by
    refine x.generated (fun a => ∃ b, PairCol x y a b) ⟨⊥, .bot⟩ ⟨⊤, .top⟩ ?_
      (fun r => ⟨_, .actual r⟩)
    rintro a a' ⟨b, h⟩ ⟨b', h'⟩
    exact ⟨_, .meet h h'⟩
  right := by
    refine y.generated (fun b => ∃ a, PairCol x y a b) ⟨⊥, .bot⟩ ⟨⊤, .top⟩ ?_
      (fun r => ⟨_, .actual r⟩)
    rintro b b' ⟨a, h⟩ ⟨a', h'⟩
    exact ⟨_, .meet h h'⟩
  bot := .bot
  top := .top
  meet := .meet

/-- Concatenation, with the two sets of coordinates indexed by their disjoint sum. -/
def pairSet {ι κ : Type} (a : Set ι) (b : Set κ) : Set (ι ⊕ κ) :=
  {i | Sum.elim (fun j => j ∈ a) (fun k => k ∈ b) i}

theorem shapePair_eq (x : X A) (y : X B) :
    shape (Sum.elim x.row y.row) =
    {u | ∃ a b, (joint x y).rel a b ∧ pairSet a.val b.val = u} := by
  have hz : pairSet (⊥ : A.E).val (⊥ : B.E).val = ∅ :=
    Set.ext fun i => by cases i <;> rfl
  have ht : pairSet (⊤ : A.E).val (⊤ : B.E).val = Set.univ :=
    Set.ext fun i => by cases i <;> rfl
  have hm (a a' : A.E) (b b' : B.E) :
      pairSet (a ⊓ a').val (b ⊓ b').val = pairSet a.val b.val ∩ pairSet a'.val b'.val :=
    Set.ext fun i => by cases i <;> rfl
  have hc (r : C) :
      pairSet (x.col r).val (y.col r).val = {i | r ∈ Sum.elim x.row y.row i} :=
    Set.ext fun i => by cases i <;> rfl
  apply Set.ext
  intro u
  constructor
  · intro hu
    refine hu _ ⟨_, _, PairCol.bot, hz⟩ ⟨_, _, PairCol.top, ht⟩ ?_
      (fun r => ⟨_, _, PairCol.actual r, hc r⟩)
    rintro _ _ ⟨a, b, hab, rfl⟩ ⟨a', b', hab', rfl⟩
    exact ⟨_, _, (joint x y).meet hab hab', hm a a' b b'⟩
  · rintro ⟨a, b, hab, rfl⟩ v vz vt vm vc
    change PairCol x y a b at hab
    induction hab with
    | actual r => rw [hc]; exact vc r
    | bot => rw [hz]; exact vz
    | top => rw [ht]; exact vt
    | meet _ _ ih ih' => rw [hm]; exact vm _ _ ih ih'

theorem joint_eq_iff_shape {x x' : X A} {y y' : X B} :
    joint x y = joint x' y' ↔
    shape (Sum.elim x.row y.row) = shape (Sum.elim x'.row y'.row) := by
  rw [shapePair_eq, shapePair_eq]
  have sub (x x' : X A) (y y' : X B)
      (h : {u | ∃ a b, (joint x y).rel a b ∧ pairSet a.val b.val = u} ⊆
           {u | ∃ a b, (joint x' y').rel a b ∧ pairSet a.val b.val = u})
      (a : A.E) (b : B.E) (hab : (joint x y).rel a b) : (joint x' y').rel a b := by
    obtain ⟨a', b', hr, he⟩ := h ⟨a, b, hab, rfl⟩
    have ha : a' = a := Subtype.ext (Set.ext fun i => Set.ext_iff.mp he (.inl i))
    have hb : b' = b := Subtype.ext (Set.ext fun j => Set.ext_iff.mp he (.inr j))
    exact ha ▸ hb ▸ hr
  constructor
  · intro e
    rw [e]
  · intro h
    exact J.ext fun a b => ⟨sub x x' y y' h.le a b, sub x' x y' y h.ge a b⟩

theorem joint_le_iff {x : X A} {y : X B} {R : J A B} :
    (∀ a b, (joint x y).rel a b → R.rel a b) ↔ ∀ r, R.rel (x.col r) (y.col r) := by
  constructor
  · exact fun h r => h _ _ (.actual r)
  · intro h a b hab
    change PairCol x y a b at hab
    induction hab with
    | actual r => exact h r
    | bot => exact R.bot
    | top => exact R.top
    | meet _ _ ih ih' => exact R.meet ih ih'

theorem joint_self (x : X A) : joint x x = J.id A := by
  apply J.ext
  have h := (joint_le_iff (x := x) (y := x) (R := J.id A)).2 fun _ => rfl
  refine fun a b => ⟨h a b, ?_⟩
  intro e
  obtain ⟨c, hc⟩ := (joint x x).left a
  exact (show c = b from (h a c hc : a = c).symm.trans e) ▸ hc

theorem joint_conv (x : X A) (y : X B) : joint y x = (joint x y).conv := by
  have sub (A B : Shape Tag) (x : X A) (y : X B) :=
    (joint_le_iff (x := x) (y := y) (R := (joint y x).conv)).2
      (fun r => PairCol.actual r)
  exact J.ext fun a b => ⟨sub B A y x a b, sub A B x y b a⟩

/-- Code disjoint streams in Cantor space. Outside their countable union use the zero column. -/
theorem streams {F : Type} [Countable F] (zero : F) :
    ∃ f : C → F, Set.Countable {r | f r ≠ zero} ∧ ∀ a, Set.Infinite {r | f r = a} := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat (F × ℕ)
  let e : F × ℕ → C := fun p i => decide (i = n p)
  have he : Function.Injective e := by
    intro u v h
    have hh := congrFun h (n u)
    simp only [e, decide_true, eq_comm (a := true), decide_eq_true_eq] at hh
    exact hn hh
  refine ⟨Function.extend e Prod.fst (fun _ => zero), (Set.countable_range e).mono ?_, ?_⟩
  · intro r hr
    by_contra h
    exact hr (Function.extend_apply' (f := e) Prod.fst _ r h)
  · intro a
    have hi : Function.Injective (fun i : ℕ => e (a, i)) := fun _ _ h =>
      congrArg Prod.snd (he h)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨i, rfl⟩
    exact he.extend_apply Prod.fst _ (a, i)

private def project {F : Type} {zero : F} {f : C → F}
    (hf : Set.Countable {r | f r ≠ zero}) (hs : Function.Surjective f)
    (p : F → A.E) (hp : p zero = ⊥) (sp : Function.Surjective p) : X A where
  col := p ∘ f
  countable := hf.mono (fun _ h e => h ((congrArg p e).trans hp))
  generated := by
    intro P _ _ _ h a
    obtain ⟨r, rfl⟩ := sp.comp hs a
    exact h r

private theorem joint_eq {x : X A} {y : X B} (R : J A B)
    (h : ∀ r, R.rel (x.col r) (y.col r))
    (k : ∀ a b, R.rel a b → ∃ r, x.col r = a ∧ y.col r = b) : joint x y = R := by
  refine J.ext fun a b => ⟨(joint_le_iff (x := x) (y := y) (R := R)).2 h a b, ?_⟩
  intro hab
  obtain ⟨r, rfl, rfl⟩ := k a b hab
  exact PairCol.actual r

/-- Realize all consistent triples. The three extension hypotheses say that every
pair in each of the indicated projections really does extend to a triple. -/
theorem realize_triple (R : J A B) (S : J B D) (T : J A D)
    (hR : ∀ a b, R.rel a b → ∃ d, S.rel b d ∧ T.rel a d)
    (hS : ∀ b d, S.rel b d → ∃ a, R.rel a b ∧ T.rel a d)
    (hT : ∀ a d, T.rel a d → ∃ b, R.rel a b ∧ S.rel b d) :
    ∃ (x : X A) (y : X B) (z : X D), joint x y = R ∧ joint y z = S ∧ joint x z = T := by
  let F := {p : A.E × B.E × D.E //
    R.rel p.1 p.2.1 ∧ S.rel p.2.1 p.2.2 ∧ T.rel p.1 p.2.2}
  let zero : F := ⟨(⊥, ⊥, ⊥), R.bot, S.bot, T.bot⟩
  obtain ⟨f, hf, inf⟩ := streams zero
  have hs : Function.Surjective f := fun t => (inf t).nonempty
  let x : X A := project hf hs (fun t => t.val.1) rfl (by
    intro a
    obtain ⟨b, r⟩ := R.left a
    obtain ⟨d, s, t⟩ := hR a b r
    exact ⟨⟨(a,b,d), r, s, t⟩, rfl⟩)
  let y : X B := project hf hs (fun t => t.val.2.1) rfl (by
    intro b
    obtain ⟨a, r⟩ := R.right b
    obtain ⟨d, s, t⟩ := hR a b r
    exact ⟨⟨(a,b,d), r, s, t⟩, rfl⟩)
  let z : X D := project hf hs (fun t => t.val.2.2) rfl (by
    intro d
    obtain ⟨a, t⟩ := T.right d
    obtain ⟨b, r, s⟩ := hT a d t
    exact ⟨⟨(a,b,d), r, s, t⟩, rfl⟩)
  refine ⟨x, y, z, joint_eq R (fun i => (f i).property.1) ?_,
    joint_eq S (fun i => (f i).property.2.1) ?_, joint_eq T (fun i => (f i).property.2.2) ?_⟩
  · intro a b r
    obtain ⟨d, s, t⟩ := hR a b r
    obtain ⟨i, hi⟩ := hs ⟨(a,b,d), r, s, t⟩
    exact ⟨i, congrArg (fun v : F => v.val.1) hi, congrArg (fun v : F => v.val.2.1) hi⟩
  · intro b d s
    obtain ⟨a, r, t⟩ := hS b d s
    obtain ⟨i, hi⟩ := hs ⟨(a,b,d), r, s, t⟩
    exact ⟨i, congrArg (fun v : F => v.val.2.1) hi, congrArg (fun v : F => v.val.2.2) hi⟩
  · intro a d t
    obtain ⟨b, r, s⟩ := hT a d t
    obtain ⟨i, hi⟩ := hs ⟨(a,b,d), r, s, t⟩
    exact ⟨i, congrArg (fun v : F => v.val.1) hi, congrArg (fun v : F => v.val.2.2) hi⟩

theorem realize (R : J A B) : ∃ (x : X A) (y : X B), joint x y = R := by
  obtain ⟨x, y, _, h, _⟩ := realize_triple R (J.id B) R
    (fun _ b r => ⟨b, rfl, r⟩) (by
      intro b d e
      obtain ⟨a, r⟩ := R.right b
      exact ⟨a, r, (show b = d from e) ▸ r⟩) (fun _ d r => ⟨d, r, rfl⟩)
  exact ⟨x, y, h⟩

end CE

/-! Tagged acceptance from a single family of answers on exact input shapes.
The only hypothesis on answers is invariance under equal joint shapes. -/
namespace CE

variable {Tag : Type} {Y : Type*} {A B D : Shape Tag}

def Invariant (f : {A : Shape Tag} → X A → Y) : Prop :=
  ∀ {A B : Shape Tag} (x x' : X A) (y y' : X B),
    joint x y = joint x' y' → (f x = f y ↔ f x' = f y')

/-- Acceptance is witnessed by equality on one realization. -/
def Accept (f : {A : Shape Tag} → X A → Y) (R : J A B) : Prop :=
  ∃ (x : X A) (y : X B), joint x y = R ∧ f x = f y

namespace Invariant

variable {f : {A : Shape Tag} → X A → Y} (h : Invariant f)

include h in
theorem transfer {R : J A B} {x : X A} {y : X B} (e : joint x y = R) :
    Accept f R ↔ f x = f y := by
  constructor
  · rintro ⟨x', y', e', k⟩
    exact (h x' x y' y (e'.trans e.symm)).mp k
  · exact fun k => ⟨x, y, e, k⟩

/-- L220–227. The common middle input witnesses composition on one triple. -/
def rule : Rule Tag where
  ok R := Accept f R
  id A := by
    obtain ⟨x, _, _⟩ := realize (J.id A)
    exact ⟨x, x, joint_self x, rfl⟩
  conv := by
    rintro _ _ _ ⟨x, y, rfl, k⟩
    exact ⟨y, x, joint_conv x y, k.symm⟩
  comp := by
    intro A B D R S hr hs
    obtain ⟨x, y, z, ex, ey, ez⟩ := realize_triple R S (R.comp S)
      (fun a b r => by
        obtain ⟨d, s⟩ := S.left b
        exact ⟨d, s, b, r, s⟩)
      (fun b d s => by
        obtain ⟨a, r⟩ := R.right b
        exact ⟨a, r, b, r, s⟩)
      (fun _ _ t => t)
    exact ⟨x, z, ez, ((h.transfer ex).mp hr).trans ((h.transfer ey).mp hs)⟩

theorem correct (x : X A) (y : X B) : h.rule.ok (joint x y) ↔ f x = f y :=
  h.transfer rfl

/-- L241–243. The two projections to the third input are both the full E. -/
theorem down_equiv {E S : J A A} (he : h.rule.ok E) (eqv : Equivalence E.rel)
    (hs : ∀ a b, S.rel a b → E.rel a b) : h.rule.ok S := by
  obtain ⟨x, y, z, ex, ey, ez⟩ := realize_triple S E E
    (fun a b r => ⟨b, eqv.refl b, hs a b r⟩)
    (fun b c s => by
      obtain ⟨a, r⟩ := S.right b
      exact ⟨a, r, eqv.trans (hs a b r) s⟩)
    (fun a c t => by
      obtain ⟨b, r⟩ := S.left a
      exact ⟨b, r, eqv.trans (eqv.symm (hs a b r)) t⟩)
  exact ⟨x, y, ex, ((h.transfer ez).mp he).trans ((h.transfer ey).mp he).symm⟩

/-- L244–246. The shared right-coordinate relation is an equivalence because
P fills each rectangle. The projection S P⁻¹ is contained in P P⁻¹. -/
theorem down {P S : J A B} (hp : h.rule.ok P)
    (hd : ∀ {a b a' b'}, P.rel a b → P.rel a' b → P.rel a' b' → P.rel a b')
    (hs : ∀ a b, S.rel a b → P.rel a b) : h.rule.ok S := by
  have eqv : Equivalence (P.comp P.conv).rel := by
    constructor
    · intro a
      obtain ⟨b, r⟩ := P.left a
      exact ⟨b, r, r⟩
    · rintro _ _ ⟨b, r, s⟩
      exact ⟨b, s, r⟩
    · rintro _ _ _ ⟨b, r, s⟩ ⟨d, t, u⟩
      exact ⟨d, hd r s t, u⟩
  have ht : h.rule.ok (S.comp P.conv) := by
    apply h.down_equiv (h.rule.comp hp (h.rule.conv hp)) eqv
    rintro a _ ⟨b, r, s⟩
    exact ⟨b, hs a b r, s⟩
  obtain ⟨x, x', y, ex, ey, ez⟩ := realize_triple (S.comp P.conv) P S
    (by
      rintro _ _ ⟨b, r, s⟩
      exact ⟨b, s, r⟩)
    (fun a' b s => by
      obtain ⟨a, r⟩ := S.right b
      exact ⟨a, ⟨b, r, s⟩, r⟩)
    (fun a b r => by
      obtain ⟨a', s⟩ := P.right b
      exact ⟨a', ⟨b, r, s⟩, s⟩)
  exact ⟨x, y, ez, ((h.transfer ex).mp ht).trans ((h.transfer ey).mp hp)⟩

end Invariant
end CE

namespace CE

variable {Tag : Type} {A : Shape Tag}

/-- Shapes for one map at one arity. -/
abbrev Fixed (t : Tag) (n : ℕ) := {B : Shape Tag // B.tag = t ∧ B.arity = n}

instance fixed_finite (t : Tag) (n : ℕ) : Finite (Fixed t n) := by
  refine Finite.of_injective (fun B : Fixed t n =>
    show Set (Set (Fin n)) from B.2.2 ▸ B.1.cols) ?_
  rintro ⟨⟨t₁, n₁, c, _, _, _⟩, ht, hn⟩ ⟨⟨t₂, n₂, e, _, _, _⟩, ht', hn'⟩ h
  change t₁ = t at ht
  change t₂ = t at ht'
  change n₁ = n at hn
  change n₂ = n at hn'
  subst t₁ t₂ n₁ n₂
  change c = e at h
  subst e
  rfl

/-- Even arbitrary acceptance tables form a finite type. -/
theorem finite_rules (t : Tag) (n : ℕ) :
    Finite (∀ B D : Fixed t n, J B.val D.val → Prop) := by
  infer_instance

/-- Evaluating fixed-tag rules on any collection of inputs still gives only
finitely many comparison predicates, even when the input types are infinite. -/
theorem finite_readouts (t : Tag) (n : ℕ) (Y : Fixed t n → Type)
    (pairs : ∀ B D : Fixed t n, Y B → Y D → J B.val D.val) :
    (Set.range fun R : Rule Tag => fun B D x y => R.ok (pairs B D x y)).Finite := by
  let eval := fun (F : ∀ B D : Fixed t n, J B.val D.val → Prop) B D x y => F B D (pairs B D x y)
  let _ := finite_rules t n
  refine (Set.finite_univ.image eval).subset ?_
  rintro _ ⟨R, rfl⟩
  exact ⟨fun _ _ => R.ok, Set.mem_univ _, rfl⟩

section QuotientTests

variable {β : Type} [Min β] (q : A.E → β) (onto : Function.Surjective q)
  (pres : ∀ a b, q (a ⊓ b) = q a ⊓ q b)
include onto pres

/-- The inverse image of the principal filter of v is generated by a column of A. -/
theorem principal_preimage (v : β) :
    ∃ d : A.E, ∀ a : A.E, v ⊓ q a = v ↔ d.val ⊆ a.val := by
  obtain ⟨x, rfl⟩ := onto v
  have assoc (a b : A.E) : q x ⊓ (q a ⊓ q b) = (q x ⊓ q a) ⊓ q b := by
    rw [← pres, ← pres, ← pres, ← pres]
    exact congrArg q (Subtype.ext (Set.inter_assoc _ _ _).symm)
  let s := {a : A.E | q x ⊓ q a = q x}
  have bound : ∃ d ∈ s, ∀ a ∈ s, d.val ⊆ a.val := by
    refine Set.Finite.induction_on_subset
      (motive := fun t _ => ∃ d ∈ s, ∀ a ∈ t, d.val ⊆ a.val) s (Set.toFinite s) ?_ ?_
    · refine ⟨x, ?_, fun _ h => False.elim h⟩
      change q x ⊓ q x = q x
      rw [← pres]
      exact congrArg q (Subtype.ext (Set.inter_self _))
    · intro a t ha _ _ ih
      obtain ⟨d, hd, h⟩ := ih
      refine ⟨a ⊓ d, ?_, ?_⟩
      · change q x ⊓ q a = q x at ha
        change q x ⊓ q (a ⊓ d) = q x
        rw [pres, assoc, ha]
        exact hd
      · intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact Set.inter_subset_left
        · exact Set.inter_subset_right.trans (h b hb)
  obtain ⟨d, hd, h⟩ := bound
  refine ⟨d, fun a => ⟨h a, fun ha => ?_⟩⟩
  have eq : d ⊓ a = d := Subtype.ext (Set.inter_eq_self_of_subset_left ha)
  change q x ⊓ q d = q x at hd
  calc
    q x ⊓ q a = (q x ⊓ q d) ⊓ q a := congrArg (· ⊓ q a) hd.symm
    _ = q x := by rw [← assoc, ← pres, eq, hd]

/-- Principal filters separate the quotient values. -/
theorem tests_separate (v w : β) :
    v = w ↔ ∀ b, (b ⊓ v = b ↔ b ⊓ w = b) := by
  refine ⟨by rintro rfl b; exact Iff.rfl, fun h => ?_⟩
  obtain ⟨x, rfl⟩ := onto v
  obtain ⟨y, rfl⟩ := onto w
  have idem (a : A.E) : q a ⊓ q a = q a := by
    rw [← pres]
    exact congrArg q (Subtype.ext (Set.inter_self _))
  calc
    q x = q x ⊓ q y := ((h _).mp (idem x)).symm
    _ = q y ⊓ q x := by
      rw [← pres, ← pres]
      exact congrArg q (Subtype.ext (Set.inter_comm _ _))
    _ = q y := (h _).mpr (idem y)

/-- For actual columns, the tests are precisely intersections of arguments. -/
theorem filter_intersections (p : (ℕ → Bool) → A.E) :
    ∃ d : β → A.E,
      (∀ v r, v ⊓ q (p r) = v ↔ ∀ i ∈ (d v).val, i ∈ (p r).val) ∧
      ∀ r s, q (p r) = q (p s) ↔
        ∀ v, ((∀ i ∈ (d v).val, i ∈ (p r).val) ↔ ∀ i ∈ (d v).val, i ∈ (p s).val) := by
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice (principal_preimage q onto pres)
  have test (v r) : v ⊓ q (p r) = v ↔ ∀ i ∈ (d v).val, i ∈ (p r).val :=
    (hd v (p r)).trans (Iff.of_eq Set.subset_def)
  refine ⟨d, test, fun r s => (tests_separate q onto pres _ _).trans ?_⟩
  exact forall_congr' fun v => iff_congr (test v r) (test v s)

/-- One family of indices works simultaneously on every tuple of this shape,
including the empty intersection. -/
theorem row_intersections :
    ∃ d : β → A.E, ∀ (p : (ℕ → Bool) → A.E) (S : Fin A.arity → Set (ℕ → Bool)),
      (∀ r, (p r).val = {i | r ∈ S i}) →
      ∀ v, {r | v ⊓ q (p r) = v} = ⋂ i ∈ (d v).val, S i := by
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice (principal_preimage q onto pres)
  refine ⟨d, fun p S hp v => Set.ext fun r => ?_⟩
  simp only [Set.mem_ofPred_eq, hd, Set.subset_def, hp, Set.mem_iInter]

end QuotientTests

end CE

/-! L204–217, 241–256. A rule on all tagged shapes, with identity, inverse and
composition laws, is recovered from its induced equality. -/
namespace CE
noncomputable section
variable {Tag : Type} {A B D : Shape Tag}

structure System (Tag : Type) where
  M : ∀ A : Shape Tag, Obj A
  allow : {A B : Shape Tag} → (M A).Iso (M B) → Prop
  id : ∀ A, allow (Obj.Iso.id (M A))
  inv : ∀ {A B} {s : (M A).Iso (M B)}, allow s → allow s.inv
  mul : ∀ {A B D} {s : (M A).Iso (M B)} {t : (M B).Iso (M D)},
    allow s → allow t → allow (s.mul t)

namespace Rule
variable (F : Rule Tag)

/-- Test each isomorphism by the full preimage of its graph. -/
def system : System Tag where
  M := F.obj
  allow s := F.ok s.graph
  id A := by
    have e : (Obj.Iso.id (F.obj A)).graph = F.theta A := J.ext fun _ _ => F.exact_iff
    rw [e]
    exact F.theta_ok A
  inv := by
    intro A B s h
    rw [Obj.Iso.graph_conv]
    exact F.conv h
  mul := by
    intro A B D s t h k
    rw [Obj.Iso.graph_mul]
    exact F.comp h k

theorem forward {R : J A B} (h : F.ok R) :
    ∃ s : (F.obj A).Iso (F.obj B), F.system.allow s ∧
      (∀ a b, R.rel a b → s.graph.rel a b) ∧ F.sat R = s.graph := by
  obtain ⟨s, e, _⟩ := F.graph_iso h
  refine ⟨s, ?_, ?_, e⟩
  · change F.ok s.graph
    rw [← e]
    exact F.sat_ok h
  · rw [← e]
    exact fun _ _ r => F.sat_contains r

end Rule

namespace System
variable (G : System Tag)

/-- A comparison on joint shapes, without referring to a chosen input. -/
def table (R : J A B) : Prop :=
  ∃ s : (G.M A).Iso (G.M B), G.allow s ∧ ∀ a b, R.rel a b → s.graph.rel a b

/-- The literal equality of functions on all Cantor points. -/
def matchOn (x : X A) (y : X B) : Prop :=
  ∃ s : (G.M A).Iso (G.M B), G.allow s ∧
    (G.M B).q ∘ y.col = s.e ∘ (G.M A).q ∘ x.col

theorem actual (x : X A) (y : X B) : G.table (joint x y) ↔ G.matchOn x y := by
  constructor
  · rintro ⟨s, h, k⟩
    exact ⟨s, h, funext fun r => (show s.e _ = _ from
      (joint_le_iff (x := x) (y := y) (R := s.graph)).mp k r).symm⟩
  · rintro ⟨s, h, e⟩
    exact ⟨s, h, joint_le_iff.mpr fun r => (congrFun e r).symm⟩

/-- An accepted diagonal forces the isomorphism to be the identity. -/
theorem diagonal {R : J A A} (d : R.Diag) {s : (G.M A).Iso (G.M A)}
    (h : ∀ a b, R.rel a b → s.graph.rel a b) : s = Obj.Iso.id (G.M A) := by
  refine Obj.Iso.ext ((G.M A).onto.forall.mpr ?_)
  exact fun a => h a a (d a)

/-- Recovery of the proposed kernel from the induced table. -/
theorem recover_kernel {F : Rule Tag}
    (h : ∀ {U V} (R : J U V), F.ok R ↔ G.table R) (A : Shape Tag) :
    F.theta A = (Obj.Iso.id (G.M A)).graph := by
  apply J.ext
  obtain ⟨s, _, k⟩ := (h _).mp (F.theta_ok A)
  have e := G.diagonal (F.refl A) k
  subst s
  refine fun a b => ⟨k a b, fun p => ?_⟩
  have ok : F.ok (Obj.Iso.id (G.M A)).graph :=
    (h _).mpr ⟨_, G.id A, fun _ _ r => r⟩
  exact F.dominates ok (fun _ => rfl) p

theorem recover_iso (s : (G.M A).Iso (G.M B)) : G.table s.graph ↔ G.allow s := by
  constructor
  · rintro ⟨t, ht, k⟩
    have e : t = s := Obj.Iso.same k (fun _ _ p => p)
    exact e ▸ ht
  · exact fun h => ⟨s, h, fun _ _ p => p⟩

abbrev Input (Tag : Type) := Σ A : Shape Tag, X A

/-- The converse on the disjoint union across tags and arities. -/
def setoid : Setoid (Input Tag) where
  r x y := G.matchOn x.2 y.2
  iseqv := by
    constructor
    · exact fun x => ⟨_, G.id x.1, rfl⟩
    · rintro x y ⟨s, hs, e⟩
      refine ⟨_, G.inv hs, funext fun r => ?_⟩
      exact (s.e.symm_apply_eq.mpr (congrFun e r)).symm
    · rintro x y z ⟨s, hs, e⟩ ⟨t, ht, k⟩
      exact ⟨_, G.mul hs ht, funext fun r => (congrFun k r).trans
        (congrArg t.e (congrFun e r))⟩

def answer (x : X A) : Quotient G.setoid := Quotient.mk G.setoid ⟨A, x⟩

theorem answer_iff (x : X A) (y : X B) : G.answer x = G.answer y ↔ G.matchOn x y :=
  ⟨Quotient.exact, @Quotient.sound _ G.setoid ⟨A, x⟩ ⟨B, y⟩⟩

theorem invariant : Invariant (fun {_} x => G.answer x) := by
  intro A B x x' y y' e
  rw [G.answer_iff, G.answer_iff, ← G.actual, ← G.actual, e]

theorem induced (R : J A B) : (Invariant.rule G.invariant).ok R ↔ G.table R := by
  obtain ⟨x, y, rfl⟩ := realize R
  exact (Invariant.correct G.invariant x y).trans ((G.answer_iff x y).trans (G.actual x y).symm)

theorem recover (A : Shape Tag) :
    (∀ a b, ((Invariant.rule G.invariant).theta A).rel a b ↔ (G.M A).q a = (G.M A).q b) ∧
    (∀ {B : Shape Tag} (s : (G.M A).Iso (G.M B)),
      (Invariant.rule G.invariant).ok s.graph ↔ G.allow s) := by
  rw [G.recover_kernel (fun R => G.induced R) A]
  exact ⟨fun _ _ => Iff.rfl, fun s => (G.induced _).trans (G.recover_iso s)⟩

end System

namespace Invariant
variable {Y : Type*} {f : {A : Shape Tag} → X A → Y} (h : Invariant f)

/-- Every subdirect meet relation inside an accepted graph is accepted. -/
theorem same_iso {s : (h.rule.obj A).Iso (h.rule.obj B)}
    (hs : h.rule.system.allow s) {S : J A B}
    (k : ∀ a b, S.rel a b → s.graph.rel a b) : h.rule.ok S := by
  refine h.down (P := s.graph) hs ?_ k
  intro a b a' b' p q r
  change s.e _ = _ at p q r ⊢
  exact p.trans (q.symm.trans r)

theorem sub_saturated {R S : J A B} (hr : h.rule.ok R)
    (k : ∀ a b, S.rel a b → (h.rule.sat R).rel a b) : h.rule.ok S := by
  obtain ⟨s, hs, _, e⟩ := h.rule.forward hr
  rw [e] at k
  exact h.same_iso hs k

theorem table_iff (R : J A B) : h.rule.ok R ↔ h.rule.system.table R := by
  constructor
  · intro hr
    obtain ⟨s, hs, k, _⟩ := h.rule.forward hr
    exact ⟨s, hs, k⟩
  · rintro ⟨s, hs, k⟩
    exact h.same_iso hs k

theorem canonical (x : X A) (y : X B) : f x = f y ↔ h.rule.system.matchOn x y :=
  (h.correct x y).symm.trans ((h.table_iff _).trans (h.rule.system.actual x y))

end Invariant

namespace System
variable (G : System Tag)

/-- A finite collection of indices determines quotient values for all inputs of a shape. -/
theorem intersections (A : Shape Tag) :
    ∃ d : (G.M A).Q → A.E, ∀ (x : X A) (v : (G.M A).Q),
      {r | v ⊓ (G.M A).q (x.col r) = v} = ⋂ i ∈ (d v).val, x.row i := by
  obtain ⟨d, h⟩ := row_intersections (G.M A).q (G.M A).onto (G.M A).map_inf
  exact ⟨d, fun x => h x.col x.row x.col_eq⟩

/-- L216–217. The tests transform by the same allowed isomorphism at every point. -/
theorem symmetry (A : Shape Tag) :
    ∃ d : (G.M A).Q → A.E, ∀ x y : X A, G.matchOn x y ↔
      ∃ s : (G.M A).Iso (G.M A), G.allow s ∧ ∀ v,
        (⋂ i ∈ (d v).val, x.row i) = (⋂ i ∈ (d (s.e v)).val, y.row i) := by
  obtain ⟨d, hd⟩ := G.intersections A
  refine ⟨d, fun x y => ?_⟩
  have test (s : (G.M A).Iso (G.M A)) (v u : (G.M A).Q) :
      v ⊓ u = v ↔ s.e v ⊓ s.e u = s.e v := by
    rw [← s.meet, s.e.injective.eq_iff]
  constructor
  · rintro ⟨s, hs, e⟩
    refine ⟨s, hs, fun v => ?_⟩
    rw [← hd, ← hd]
    apply Set.ext
    intro r
    have k : (G.M A).q (y.col r) = s.e ((G.M A).q (x.col r)) := congrFun e r
    simp only [Set.mem_ofPred_eq, k]
    exact test s _ _
  · rintro ⟨s, hs, e⟩
    refine ⟨s, hs, funext fun r => ?_⟩
    change (G.M A).q (y.col r) = s.e ((G.M A).q (x.col r))
    refine (tests_separate (G.M A).q (G.M A).onto (G.M A).map_inf _ _).mpr ?_
    intro w
    obtain ⟨v, rfl⟩ := s.e.surjective w
    have k := e v
    rw [← hd, ← hd] at k
    exact (Set.ext_iff.mp k r).symm.trans (test s v _)

end System

/-- L215–216, restricted to a fixed map and arity. -/
theorem fixed_finiteness (t : Tag) (n : ℕ) :
    (Set.range fun G : System Tag => fun (A B : Fixed t n) (x : X A.val) (y : X B.val) =>
      G.matchOn x y).Finite := by
  apply (finite_readouts t n (fun A => X A.val) (fun _ _ => joint)).subset
  rintro _ ⟨G, rfl⟩
  refine ⟨Invariant.rule G.invariant, ?_⟩
  funext A B x y
  exact propext ((G.induced _).trans (G.actual x y))

end
end CE

/-! Transport from mixed tests on one fixed copy, including repeated rows.
The hypothesis below concerns binary colors on distinct inputs, before any quotient exists. -/
namespace CE
noncomputable section

abbrev Small := {s : Set C // s.Countable}
abbrev Large := {s : Set C // s.Countable ∧ s.Infinite}

variable {ι κ : Type}

theorem shape_reindex (s : ι → Set C) (j : κ → ι) :
    shape (s ∘ j) = (fun a => j ⁻¹' a) '' shape s := by
  apply Set.ext
  intro a
  constructor
  · intro ha
    apply ha
    · exact ⟨∅, fun _ hz _ _ _ => hz, rfl⟩
    · exact ⟨Set.univ, fun _ _ ht _ _ => ht, rfl⟩
    · rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨b ∩ c, fun u hz ht hm hr => hm _ _ (hb u hz ht hm hr) (hc u hz ht hm hr), rfl⟩
    · intro r
      exact ⟨{i | r ∈ s i}, fun _ _ _ _ hr => hr r, rfl⟩
  · rintro ⟨b, hb, rfl⟩ u hz ht hm hr
    exact hb {d | j ⁻¹' d ∈ u} hz ht (fun _ _ => hm _ _) hr

def sh (s : ι → Small) := shape (fun i => (s i).val)

theorem coincidence (s : ι → Small) (i j : ι) :
    s i = s j ↔ ∀ a ∈ sh s, i ∈ a ↔ j ∈ a := by
  constructor
  · intro h a ha
    refine ha {b | i ∈ b ↔ j ∈ b} Iff.rfl Iff.rfl (fun _ _ p q => and_congr p q) ?_
    intro r
    change r ∈ (s i).val ↔ r ∈ (s j).val
    rw [h]
  · intro h
    exact Subtype.ext (Set.ext fun r => h {k | r ∈ (s k).val} (fun _ _ _ _ hc => hc r))

/-- Test every equality pattern on a tuple of distinct coordinates. -/
def Distinct (P : (ι → Small) → Prop) : Prop :=
  ∀ (k : ℕ) (π : ι → Fin k), Function.Surjective π →
    ∀ u v : Fin k → Small, Function.Injective u → Function.Injective v →
      sh u = sh v → (P (u ∘ π) ↔ P (v ∘ π))

theorem split_repeats [Finite ι] {P : (ι → Small) → Prop} (h : Distinct P)
    {s t : ι → Small} (e : sh s = sh t) : P s ↔ P t := by
  have same (i j : ι) : s i = s j ↔ t i = t j := by
    rw [coincidence, coincidence t, e]
  let _ : Finite (Set.range s) := Finite.of_surjective _ Set.rangeFactorization_surjective
  let _ := Fintype.ofFinite (Set.range s)
  let k := Fintype.card (Set.range s)
  let w : Set.range s ≃ Fin k := Fintype.equivFin _
  let π := w ∘ Set.rangeFactorization s
  have onto : Function.Surjective π := w.surjective.comp Set.rangeFactorization_surjective
  obtain ⟨j, hj⟩ := onto.hasRightInverse
  have pat (a b : ι) : π a = π b ↔ s a = s b := by
    change w _ = w _ ↔ _
    rw [w.injective.eq_iff]
    exact Subtype.ext_iff
  have hs : Function.Injective (s ∘ j) :=
    fun a b q => (hj a).symm.trans (((pat _ _).mpr q).trans (hj b))
  have ht : Function.Injective (t ∘ j) := fun a b q => hs ((same (j a) (j b)).mpr q)
  have es : (s ∘ j) ∘ π = s := funext fun i => (pat _ _).mp (hj (π i))
  have et : (t ∘ j) ∘ π = t :=
    funext fun i => (same _ _).mp ((pat _ _).mp (hj (π i)))
  have ej : sh (s ∘ j) = sh (t ∘ j) :=
    (shape_reindex (fun i => (s i).val) j).trans
      ((congrArg (fun l => (fun a => j ⁻¹' a) '' l) e).trans
        (shape_reindex (fun i => (t i).val) j).symm)
  have r := h k π onto _ _ hs ht ej
  rw [es, et] at r
  exact r

variable {Tag : Type} {Y : Type*} {arity : Tag → ℕ}
abbrev Family (arity : Tag → ℕ) (Y : Type*) := (t : Tag) → (Fin (arity t) → Large) → Y

def mixed (f : Family arity Y) (e : Small → Large) (t u : Tag)
    (z : Fin (arity t) ⊕ Fin (arity u) → Small) : Prop :=
  f t (fun i => e (z (.inl i))) = f u (fun i => e (z (.inr i)))

def Tests (f : Family arity Y) (e : Small → Large) : Prop :=
  ∀ t u, Distinct (mixed f e t u)

/-- Pad unused indices solely to give a total family on the ambient space of shapes. -/
def evaluate (f : Family arity Y) (e : Small → Large) (t : Tag) {n : ℕ}
    (s : Fin n → Small) : Option Y :=
  if h : n = arity t then some (f t (e ∘ (h ▸ s))) else none

theorem eval_exact (f : Family arity Y) (e : Small → Large) (t : Tag)
    (s : Fin (arity t) → Small) : evaluate f e t s = some (f t (e ∘ s)) := by
  simp [evaluate]

theorem tests_all {f : Family arity Y} {e : Small → Large} (h : Tests f e)
    (t u : Tag) {m n : ℕ} (s s' : Fin m → Small) (v v' : Fin n → Small)
    (k : sh (Sum.elim s v) = sh (Sum.elim s' v')) :
    evaluate f e t s = evaluate f e u v ↔ evaluate f e t s' = evaluate f e u v' := by
  by_cases a : m = arity t
  · subst m
    by_cases b : n = arity u
    · subst n
      simp only [eval_exact, Option.some.injEq]
      exact split_repeats (h t u) k
    · simp [evaluate, b]
  · by_cases b : n = arity u
    · subst n
      simp [evaluate, a]
    · simp [evaluate, a, b]

variable {A B : Shape Tag}

def X.sm (x : X A) (i : Fin A.arity) : Small := ⟨x.row i, x.row_countable i⟩

theorem mixed_shape (x : X A) (y : X B) :
    sh (Sum.elim x.sm y.sm) = shape (Sum.elim x.row y.row) := by
  apply congrArg shape
  funext i
  cases i <;> rfl

def values (f : Family arity Y) (e : Small → Large) (x : X A) :=
  evaluate f e A.tag x.sm

theorem on_copy {f : Family arity Y} {e : Small → Large} (h : Tests f e) :
    Invariant (fun {_} x => values f e x) := by
  intro A B x x' y y' k
  exact tests_all h A.tag B.tag x.sm x'.sm y.sm y'.sm
    ((mixed_shape x y).trans ((joint_eq_iff_shape.mp k).trans (mixed_shape x' y').symm))

def input (t : Tag) {n : ℕ} (s : Fin n → Small) : X (tagged t (fun i => (s i).val)) :=
  rows t (fun i => (s i).val) (fun i => (s i).property)

/-- L203–214, conditional precisely on simultaneous shape canonization of the
mixed tests on the given copy. The map index determines the arity. -/
theorem eqcanon_of_tests {f : Family arity Y} {e : Small → Large} (h : Tests f e) :
    ∃ G : System Tag, ∀ t u (s : Fin (arity t) → Small) (v : Fin (arity u) → Small),
      f t (e ∘ s) = f u (e ∘ v) ↔ G.matchOn (input t s) (input u v) := by
  refine ⟨(Invariant.rule (on_copy h)).system, fun t u s v => ?_⟩
  have k := Invariant.canonical (on_copy h) (input t s) (input u v)
  change evaluate f e t s = evaluate f e u v ↔ _ at k
  rw [eval_exact, eval_exact, Option.some.injEq] at k
  exact k

/-- Equality of comparison results under a change of presentation. -/
theorem same_shapes (G : System Tag) {A' B' : Shape Tag} (x : X A) (y : X B)
    (x' : X A') (y' : X B') (ha : A = A') (hb : B = B')
    (hc : shape (Sum.elim x.row y.row) ≍ shape (Sum.elim x'.row y'.row)) :
    G.matchOn x y ↔ G.matchOn x' y' := by
  subst A' B'
  rw [← G.actual, ← G.actual, joint_eq_iff_shape.mpr (eq_of_heq hc)]

theorem shape_tag {n : ℕ} (t : Tag) {s s' : Fin n → Small} (h : sh s = sh s') :
    tagged t (fun i => (s i).val) = tagged t (fun i => (s' i).val) := by
  unfold tagged
  congr 1

theorem shape_change (G : System Tag) (t u : Tag) {m n : ℕ}
    {s s' : Fin m → Small} {v v' : Fin n → Small}
    (e : sh (Sum.elim s v) = sh (Sum.elim s' v')) :
    G.matchOn (input t s) (input u v) ↔ G.matchOn (input t s') (input u v') := by
  have proj {κ : Type} (j : κ → Fin m ⊕ Fin n) :
      sh (Sum.elim s v ∘ j) = sh (Sum.elim s' v' ∘ j) :=
    (shape_reindex (fun i => (Sum.elim s v i).val) j).trans
      ((congrArg (fun l => (fun a => j ⁻¹' a) '' l) e).trans
        (shape_reindex (fun i => (Sum.elim s' v' i).val) j).symm)
  refine same_shapes G _ _ _ _ (shape_tag t (proj Sum.inl)) (shape_tag u (proj Sum.inr)) ?_
  rw [← mixed_shape, ← mixed_shape]
  exact heq_of_eq e

def forget (s : Large) : Small := ⟨s.val, s.property.1⟩

def Preserves (e : Small → Large) : Prop :=
  ∀ (ι : Type) [Finite ι] (s : ι → Small), sh (forget ∘ e ∘ s) = sh s

/-- Every system gives actual maps on countably infinite sets with common codomain. -/
def System.maps (G : System Tag) (arity : Tag → ℕ) : Family arity (Quotient G.setoid) :=
  fun t s => G.answer (input t (forget ∘ s))

theorem converse (G : System Tag) {e : Small → Large} (he : Preserves e)
    (t u : Tag) (s : Fin (arity t) → Small) (v : Fin (arity u) → Small) :
    G.maps arity t (e ∘ s) = G.maps arity u (e ∘ v) ↔
      G.matchOn (input t s) (input u v) := by
  unfold System.maps
  rw [G.answer_iff]
  apply shape_change
  have k : Sum.elim (forget ∘ e ∘ s) (forget ∘ e ∘ v) =
      forget ∘ e ∘ Sum.elim s v := by
    funext i
    cases i <;> rfl
  rw [k]
  exact he _ _

end
end CE

/-! On enumerations with blanks, every finite shape test is Borel. -/
namespace CE
open scoped MeasureTheory

abbrev Enum (ι : Type) := ι → ℕ → (Unit ⊕ C)

variable {ι : Type}

def readRows (z : Enum ι) (i : ι) : Set C := {r | ∃ n, z i n = Sum.inr r}

/-- Inspect an arbitrary predicate on a finite-valued set after testing each bit. -/
private theorem finite_test {Z I : Type} [MeasurableSpace Z] [Finite I]
    (F : Z → Set I) (h : ∀ i, Measurable fun z => i ∈ F z)
    (P : Set I → Prop) : Measurable fun z => P (F z) := by
  have e : (fun z => P (F z)) = fun z => ∃ u : Set I, P u ∧ ∀ i, i ∈ F z ↔ i ∈ u := by
    funext z
    apply propext
    exact ⟨fun hp => ⟨F z, hp, fun _ => Iff.rfl⟩,
      fun ⟨_, hp, hu⟩ => (Set.ext hu).symm ▸ hp⟩
  rw [e]
  apply Measurable.exists
  intro u
  apply Measurable.and measurable_const
  apply Measurable.forall
  exact fun i => (h i).iff measurable_const

/-- Unlisted points have the empty column. For every other point it suffices to
compare entries against a single occurrence of that point. -/
private theorem anchors (z : Enum ι) (u : Set (Set ι)) (hz : ∅ ∈ u) :
    (∀ r, {i | r ∈ readRows z i} ∈ u) ↔
      ∀ i n, z i n = Sum.inl () ∨ {j | ∃ m, z j m = z i n} ∈ u := by
  constructor
  · intro h i n
    cases e : z i n with
    | inl b => exact Or.inl rfl
    | inr r => exact Or.inr (h r)
  · intro h r
    rcases Set.eq_empty_or_nonempty {i | r ∈ readRows z i} with e | ⟨i, n, en⟩
    · rw [e]
      exact hz
    · have hi := h i n
      rw [en] at hi
      exact hi.resolve_left (by intro h'; cases h')

theorem borel_shape [Finite ι] (P : Set (Set ι) → Prop) :
    MeasurableSet[borel (Enum ι)] {z | P (shape (readRows z))} := by
  let := borel (Enum ι)
  let : BorelSpace (Enum ι) := ⟨rfl⟩
  have ev (i : ι) (n : ℕ) : Continuous (fun z : Enum ι => z i n) :=
    (continuous_apply n).comp (continuous_apply i)
  apply measurableSet_setOfPred.mpr
  apply finite_test (fun z => shape (readRows z)) _ P
  intro a
  change Measurable (fun z : Enum ι => ∀ u : Set (Set ι), ∅ ∈ u → Set.univ ∈ u →
    (∀ i j, i ∈ u → j ∈ u → i ∩ j ∈ u) → (∀ r, {i | r ∈ readRows z i} ∈ u) → a ∈ u)
  apply Measurable.forall
  intro u
  by_cases hz : ∅ ∈ u
  · simp only [anchors _ u hz]
    apply Measurable.imp measurable_const
    apply Measurable.imp measurable_const
    apply Measurable.imp measurable_const
    refine Measurable.imp ?_ measurable_const
    apply Measurable.forall
    intro i
    apply Measurable.forall
    intro n
    apply Measurable.or
    · exact measurableSet_setOfPred.mp (isClosed_eq (ev i n) continuous_const).measurableSet
    · apply finite_test (fun z : Enum ι => {j | ∃ m, z j m = z i n}) _ (fun s => s ∈ u)
      intro j
      apply Measurable.exists
      intro m
      exact measurableSet_setOfPred.mp (isClosed_eq (ev j m) (ev i n)).measurableSet
  · simp only [hz, false_implies]
    exact measurable_const

end CE

/-! A concrete shape-preserving injection for the converse only.
It adds a common infinite row and a disjoint tagged copy of the original row. -/
namespace CE
namespace Padding

def embed (r : C) : C
  | 0 => false
  | i+1 => r i

def pad (n : ℕ) : C
  | 0 => true
  | i+1 => decide (i = n)

theorem separate (n : ℕ) (r : C) : pad n ≠ embed r := by
  intro h
  have k : true = false := congrFun h 0
  cases k

theorem emb_inj : Function.Injective embed :=
  fun _ _ e => funext fun i => congrFun e (i+1)

theorem pad_inj : Function.Injective pad := by
  intro n m e
  have h := congrFun e (n+1)
  simpa [pad] using h.symm

def copy (s : Small) : Large :=
  ⟨Set.range pad ∪ embed '' s.val,
    (Set.countable_range pad).union (s.property.image _),
    (Set.infinite_range_of_injective pad_inj).mono Set.subset_union_left⟩

theorem recover (s : Small) (r : C) : embed r ∈ (copy s).val ↔ r ∈ s.val := by
  constructor
  · rintro (⟨n, h⟩ | ⟨x, hx, e⟩)
    · exact False.elim (separate n r h)
    · exact emb_inj e ▸ hx
  · exact fun h => Or.inr ⟨r, h, rfl⟩

theorem injective : Function.Injective copy := by
  intro s t h
  apply Subtype.ext
  apply Set.ext
  intro r
  rw [← recover s, ← recover t, h]

theorem preserves : Preserves copy := by
  intro ι _ s
  have orig (r : C) : {i | embed r ∈ (copy (s i)).val} = {i | r ∈ (s i).val} :=
    Set.ext fun _ => recover _ _
  apply Set.ext
  intro a
  constructor
  · intro ha u hz ht hm hc
    refine ha u hz ht hm ?_
    intro r
    change {i | r ∈ (copy (s i)).val} ∈ u
    by_cases p : r ∈ Set.range pad
    · have k : {i | r ∈ (copy (s i)).val} = Set.univ :=
        Set.eq_univ_of_forall fun _ => Or.inl p
      exact k.symm ▸ ht
    by_cases e : r ∈ Set.range embed
    · obtain ⟨x, rfl⟩ := e
      rw [orig]
      exact hc x
    have k : {i | r ∈ (copy (s i)).val} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ (h | ⟨x, _, h⟩)
      · exact p h
      · exact e ⟨x, h⟩
    rw [k]
    exact hz
  · intro ha u hz ht hm hc
    refine ha u hz ht hm fun r => ?_
    rw [← orig]
    exact hc (embed r)

abbrev Stream := ℕ → Unit ⊕ C
def unpack (z : Stream) := {r | ∃ n, z n = Sum.inr r}
def lift (z : Stream) (i : ℕ) : Unit ⊕ C :=
  if i % 2 = 0 then Sum.inr (pad (i / 2)) else Sum.map id embed (z (i / 2))

theorem continuous : Continuous lift := by
  have c : Continuous embed := by
    apply continuous_pi
    rintro (_ | i)
    · exact continuous_const
    · exact continuous_apply i
  apply continuous_pi
  intro i
  unfold lift
  by_cases h : i % 2 = 0
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact (continuous_id.sumMap c).comp (continuous_apply _)

theorem computes (z : Stream) (s : Small) (h : unpack z = s.val) :
    unpack (lift z) = (copy s).val := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨i, hi⟩
    unfold lift at hi
    split at hi
    · exact Or.inl ⟨_, Sum.inr.inj hi⟩
    · cases k : z (i / 2) with
      | inl => rw [k] at hi; cases hi
      | inr a =>
        rw [k] at hi
        exact Or.inr ⟨a, h ▸ (show a ∈ unpack z from ⟨_, k⟩), Sum.inr.inj hi⟩
  · rintro (⟨n, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨2*n, by simp [lift]⟩
    · rw [← h] at hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨2*n+1, ?_⟩
      have h₂ : (2*n+1) / 2 = n := by omega
      simp [lift, h₂, hn]

end Padding
end CE

/-! Binary colors on enumerations with blanks. Only the upstream assertion
'ColorCopy' (L54–58, restricted to binary colors) remains an input. -/
namespace CE
noncomputable section
open scoped MeasureTheory

variable {Tag : Type} {Y : Type*} {arity : Tag → ℕ} {ι κ : Type}

def BorelTest (P : (ι → Large) → Prop) : Prop :=
  ∃ W : Set (Enum ι), MeasurableSet[borel (Enum ι)] W ∧
    ∀ (z : Enum ι) (s : ι → Large), readRows z = (fun i => (s i).val) → (z ∈ W ↔ P s)

theorem BorelTest.reindex {P : (ι → Large) → Prop} (h : BorelTest P) (j : ι → κ) :
    BorelTest (fun s : κ → Large => P (s ∘ j)) := by
  obtain ⟨W, hW, hw⟩ := h
  have c : Continuous (fun z : Enum κ => z ∘ j) :=
    continuous_pi fun i => continuous_apply (j i)
  exact ⟨_, hW.preimage c.borel_measurable, fun z s e =>
    hw (z ∘ j) (s ∘ j) (funext fun i => congrFun e (j i))⟩

def eqTest (f : Family arity Y) (t u : Tag)
    (z : Fin (arity t) ⊕ Fin (arity u) → Large) : Prop :=
  f t (z ∘ Sum.inl) = f u (z ∘ Sum.inr)

def BorelMixed (f : Family arity Y) := ∀ t u, BorelTest (eqTest f t u)

def HasLift (e : Small → Large) : Prop :=
  ∃ l : Padding.Stream → Padding.Stream,
    @Measurable _ _ (borel _) (borel _) l ∧
    ∀ z (s : Small), Padding.unpack z = s.val → Padding.unpack (l z) = (e s).val

def IsCopy (e : Small → Large) := Function.Injective e ∧ Preserves e ∧ HasLift e

theorem padding_isCopy : IsCopy Padding.copy :=
  ⟨Padding.injective, Padding.preserves, Padding.lift,
    Padding.continuous.borel_measurable, Padding.computes⟩

/-- The distinct-argument binary-color part of the earlier theorem.
This proposition is a hypothesis in eqcanon_of_colorCopy. -/
def ColorCopy : Prop :=
  ∀ (I : Type) [Countable I] (n : I → ℕ), (∀ i, 0 < n i) →
    ∀ P : ∀ i, (Fin (n i) → Large) → Prop,
    (∀ i, BorelTest (P i)) → ∃ e, IsCopy e ∧
      ∀ i (x y : Fin (n i) → Small), Function.Injective x → Function.Injective y →
        sh x = sh y → (P i (e ∘ x) ↔ P i (e ∘ y))

theorem simultaneous [Countable Tag] (upstream : ColorCopy)
    {f : Family arity Y} (hf : BorelMixed f) : ∃ e, IsCopy e ∧ Tests f e := by
  let I := Σ t : Tag, Σ u : Tag, Σ k : ℕ, Fin (arity t) ⊕ Fin (arity u) → Fin (k+1)
  let n : I → ℕ := fun i => i.2.2.1 + 1
  let P : ∀ i : I, (Fin (n i) → Large) → Prop :=
    fun i x => eqTest f i.1 i.2.1 (x ∘ i.2.2.2)
  have hP (i : I) : BorelTest (P i) := (hf _ _).reindex i.2.2.2
  obtain ⟨e, he, h⟩ := upstream I n (fun _ => Nat.succ_pos _) P hP
  refine ⟨e, he, fun t u k π _ => ?_⟩
  cases k with
  | zero =>
    intro x y _ _ _
    have eq : x = y := funext fun i => Fin.elim0 i
    rw [eq]
  | succ k => exact h ⟨t, u, k, π⟩

def Classifies (G : System Tag) (f : Family arity Y) (e : Small → Large) : Prop :=
  ∀ t u (s : Fin (arity t) → Small) (v : Fin (arity u) → Small),
    f t (e ∘ s) = f u (e ∘ v) ↔ G.matchOn (input t s) (input u v)

/-- ZFC-reading reduction. All maps, arities and mixed comparisons use the same e. -/
theorem eqcanon_of_colorCopy [Countable Tag] (upstream : ColorCopy)
    {f : Family arity Y} (hf : BorelMixed f) :
    ∃ e, IsCopy e ∧ ∃ G : System Tag, Classifies G f e := by
  obtain ⟨e, he, ht⟩ := simultaneous upstream hf
  exact ⟨e, he, eqcanon_of_tests ht⟩

/-- A shape-invariant binary test is Borel on enumerations. -/
theorem borel_of_shape [Finite ι] (P : (ι → Large) → Prop)
    (h : ∀ s t : ι → Large, sh (forget ∘ s) = sh (forget ∘ t) → (P s ↔ P t)) :
    BorelTest P := by
  let Q := fun a => ∃ s : ι → Large, sh (forget ∘ s) = a ∧ P s
  refine ⟨_, borel_shape Q, fun z s e => ?_⟩
  change Q (shape (readRows z)) ↔ P s
  rw [e]
  exact ⟨fun ⟨t, k, p⟩ => (h t s k).mp p, fun p => ⟨s, rfl, p⟩⟩

theorem maps_borel (G : System Tag) (arity : Tag → ℕ) :
    BorelMixed (G.maps arity) := by
  intro t u
  apply borel_of_shape
  intro s v e
  unfold eqTest System.maps
  rw [G.answer_iff, G.answer_iff]
  apply shape_change
  have k (z : Fin (arity t) ⊕ Fin (arity u) → Large) :
      Sum.elim (forget ∘ z ∘ Sum.inl) (forget ∘ z ∘ Sum.inr) = forget ∘ z := by
    funext i
    cases i <;> rfl
  rw [k, k]
  exact e

/-- Converse including Borel mixed equality and a single explicit copy.
The same maps also work on every shape-preserving copy. -/
theorem possible (G : System Tag) (arity : Tag → ℕ) :
    ∃ f : Family arity (Quotient G.setoid), BorelMixed f ∧
      (∀ e, IsCopy e → Classifies G f e) ∧ ∃ e, IsCopy e ∧ Classifies G f e :=
  ⟨G.maps arity, maps_borel G arity, fun _ he => converse G he.2.1,
    Padding.copy, padding_isCopy, converse G Padding.preserves⟩

end
end CE

/-! Explicit forms of the printed construction and graph on quotient classes. -/
namespace CE.Rule
noncomputable section

variable {Tag : Type} (F : Rule Tag) (A : Shape Tag)

/-- Composing just the accepted equivalences as in L230 gives exactly the
same relation as composing all accepted reflexive transitive candidates. -/
theorem printed_product :
    ∃ l : List (F.Candidate A), l.Nodup ∧
      (∀ r, r ∈ l ↔ Equivalence r.val.rel) ∧
      ∃ n, ∀ k, ((F.product A l).power (n+k)) = F.theta A := by
  classical
  obtain ⟨all, nd, hall⟩ := Finite.exists_univ_list (F.Candidate A)
  let l := all.filter (fun r => decide (Equivalence r.val.rel))
  have mem (r : F.Candidate A) : r ∈ l ↔ Equivalence r.val.rel := by
    simp [l, hall r]
  let d := F.product_diag A l
  let n := (J.stable_exists d).choose
  have h := J.power_ok F (F.product_ok A l) n
  let r : F.Candidate A := ⟨F.theta A, F.theta_ok A, F.refl A, F.trans A⟩
  have hr : r ∈ l := (mem r).mpr F.equivalence
  refine ⟨l, nd.filter _, mem, n, fun k => ?_⟩
  rw [J.stable_tail (J.stable_exists d).choose_spec]
  exact J.ext fun _ _ =>
    ⟨F.dominates h (J.close_diag d), fun p =>
      J.close_contains d (F.product_contains A l r hr p)⟩

variable {A} {B : Shape Tag}

theorem meet_compatible {a a' b b' : A.E}
    (h : (F.theta A).rel a a') (k : (F.theta A).rel b b') :
    (F.theta A).rel (a ⊓ b) (a' ⊓ b') := (F.theta A).meet h k

/-- Image of a relation in the product of the two genuine quotients. -/
def image (P : J A B) (x : (F.obj A).Q) (y : (F.obj B).Q) :=
  ∃ a b, (F.obj A).q a = x ∧ (F.obj B).q b = y ∧ P.rel a b

theorem quotient_graph {R : J A B} (h : F.ok R) :
    ∃ s : (F.obj A).Iso (F.obj B), F.system.allow s ∧ F.sat R = s.graph ∧
      (∀ x y, F.image (F.sat R) x y ↔ s.e x = y) ∧
      (∀ x, ∃! y, F.image (F.sat R) x y) ∧ (∀ y, ∃! x, F.image (F.sat R) x y) := by
  obtain ⟨s, hs, _, e⟩ := F.forward h
  have g (x y) : F.image (F.sat R) x y ↔ s.e x = y := by
    rw [e]
    constructor
    · rintro ⟨a, b, rfl, rfl, p⟩
      exact p
    · intro k
      obtain ⟨a, rfl⟩ := (F.obj A).onto x
      obtain ⟨b, rfl⟩ := (F.obj B).onto y
      exact ⟨a, b, rfl, rfl, k⟩
  refine ⟨s, hs, e, g, fun x => ⟨s.e x, (g _ _).mpr rfl, fun y p =>
    ((g _ _).mp p).symm⟩, fun y => ?_⟩
  exact ⟨s.e.symm y, (g _ _).mpr (s.e.apply_symm_apply y),
    fun x p => s.e.eq_symm_apply.mpr ((g _ _).mp p)⟩

end
end CE.Rule

namespace CE.Invariant
variable {Tag : Type} {A B : Shape Tag} {Y : Type*}
  {f : {A : Shape Tag} → X A → Y} (h : Invariant f)

/-- Every subrelation inducing a given permitted isomorphism has exactly
the same saturation as its full graph. -/
theorem identical_saturation {s : (h.rule.obj A).Iso (h.rule.obj B)}
    (hs : h.rule.system.allow s) {S : J A B}
    (k : ∀ a b, S.rel a b → s.graph.rel a b) :
    h.rule.ok S ∧ h.rule.sat S = s.graph := by
  have p := h.same_iso hs k
  obtain ⟨t, _, r, e⟩ := h.rule.forward p
  exact ⟨p, e.trans (congrArg Obj.Iso.graph (Obj.Iso.same r k))⟩

end CE.Invariant

namespace CE
variable {Tag : Type}

/-- Fixed-map finiteness on literal tuples of countable sets, before shape indexing. -/
theorem finite_tuple_rules (t : Tag) (n : ℕ) :
    (Set.range fun G : System Tag => fun x y : Fin n → Small =>
      G.matchOn (input t x) (input t y)).Finite := by
  let a : (Fin n → Small) → Fixed t n := fun x =>
    ⟨tagged t (fun i => (x i).val), rfl, rfl⟩
  let restrict := fun (F : ∀ A B : Fixed t n, X A.val → X B.val → Prop)
    (x y : Fin n → Small) => F (a x) (a y) (input t x) (input t y)
  apply ((fixed_finiteness t n).image restrict).subset
  rintro _ ⟨G, rfl⟩
  exact ⟨_, ⟨G, rfl⟩, rfl⟩
end CE
