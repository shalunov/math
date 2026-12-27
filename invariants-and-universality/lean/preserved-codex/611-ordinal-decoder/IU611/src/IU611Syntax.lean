import IU611Ground

/-! Building sets by instantiating the pure membership schemes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

include z in
@[simp] theorem single {x y : M.obj} : M.mem y (M.singleton x) ↔ y = x := by
  rw [Sets.singleton, z.pair_spec, or_self]

include z in
@[simp] theorem orderedMem {x y t : M.obj} :
    M.mem t (M.ordered x y) ↔ t = M.singleton x ∨ t = M.pair x y :=
  z.pair_spec _ _ _

include z in
theorem both {x y i : M.obj} : (∀ t, M.mem t (M.ordered x y) → M.mem i t) ↔ i = x := by
  constructor
  · exact fun h => single.mp (h _ (orderedMem.mpr (Or.inl rfl)))
  · rintro rfl t ht
    rcases orderedMem.mp ht with rfl | rfl
    · exact single.mpr rfl
    exact (z.pair_spec ..).mpr (Or.inl rfl)

include z in
theorem either {x y i : M.obj} :
    (∃ t, M.mem t (M.ordered x y) ∧ M.mem i t) ↔ i = x ∨ i = y := by
  constructor
  · rintro ⟨t, ht, hi⟩
    rcases orderedMem.mp ht with rfl | rfl
    · exact Or.inl (single.mp hi)
    exact (z.pair_spec ..).mp hi
  exact fun h => ⟨_, orderedMem.mpr (Or.inr rfl), (z.pair_spec ..).mpr h⟩

include z in
theorem orderedEq {x y i j : M.obj} :
    M.ordered x y = M.ordered i j ↔ x = i ∧ y = j := by
  constructor
  · intro h
    have hx : x = i := both (y := j) |>.mp (by rw [← h, both])
    subst i
    have hy : y = x ∨ y = j := either.mp (by rw [← h, either]; exact Or.inr rfl)
    have hj : j = x ∨ j = y := either.mp (by rw [h, either]; exact Or.inr rfl)
    exact ⟨rfl, hy.elim (fun e => hj.elim (fun g => e.trans g.symm) Eq.symm) id⟩
  rintro ⟨rfl, rfl⟩
  rfl

include z in
theorem val {f a x y : M.obj} (hf : GraphOn M f a) (h : M.atPair f x y) :
    M.mem x a ∧ y = M.app f x := by
  obtain ⟨u, hu, e⟩ := hf.1 _ h
  obtain ⟨rfl, he⟩ := orderedEq.mp e
  exact ⟨hu, he⟩

omit z in
theorem graph {f a b : M.obj} (h : M.Map f a b) : GraphOn M f a :=
  ⟨h.1, fun x hx => (h.2 x hx).2⟩

namespace F
omit z

def neg (p : Formula) := p.imp .bot
def conj (p q : Formula) := neg (p.imp (neg q))
def disj (p q : Formula) := (neg p).imp q
def iffP (p q : Formula) := conj (p.imp q) (q.imp p)
def ex (p : Formula) := neg (.all (neg p))

variable {s : Nat → M.obj} {i j : Nat} {p q : Formula}
local notation "H" => Formula.holds M.mem
@[simp] theorem eqH : H s (.eq i j) ↔ s i = s j := Iff.rfl
@[simp] theorem memH : H s (.mem i j) ↔ M.mem (s i) (s j) := Iff.rfl
@[simp] theorem impH : H s (.imp p q) ↔ (H s p → H s q) := Iff.rfl
@[simp] theorem allH : H s (.all p) ↔ ∀ x, H (push x s) p := Iff.rfl
@[simp] theorem negH : H s (neg p) ↔ ¬ H s p := Iff.rfl
@[simp] theorem conjH : H s (conj p q) ↔ H s p ∧ H s q := by
  classical
  simp [conj]
  <;> grind
@[simp] theorem disjH : H s (disj p q) ↔ H s p ∨ H s q := by
  classical
  simp [disj]
  <;> grind
@[simp] theorem iffH : H s (iffP p q) ↔ (H s p ↔ H s q) := by
  simp [iffP, iff_iff_implies_and_implies]
@[simp] theorem exH : H s (ex p) ↔ ∃ x, H (push x s) p := by
  classical
  simp [ex]

def sub (a b : Nat) : Formula := .all (.imp (.mem 0 (a+1)) (.mem 0 (b+1)))
def pair (t a b : Nat) : Formula :=
  .all (iffP (.mem 0 (t+1)) (disj (.eq 0 (a+1)) (.eq 0 (b+1))))
def op (t a b : Nat) : Formula :=
  ex (conj (pair 0 (a+1) (a+1))
    (ex (conj (pair 0 (a+2) (b+2)) (pair (t+2) 1 0))))
def edge (r x y : Nat) : Formula := ex (conj (op 0 (x+1) (y+1)) (.mem 0 (r+1)))
def rel (f a b : Nat) : Formula :=
  .all (.imp (.mem 0 (f+1)) (ex (conj (.mem 0 (a+2))
      (ex (conj (.mem 0 (b+3)) (op 2 1 0))))))
def func (f a b : Nat) : Formula :=
  conj (rel f a b) (.all (.imp (.mem 0 (a+1)) (ex (conj (edge (f+2) 1 0)
    (.all (.imp (edge (f+3) 2 0) (.eq 0 1)))))))
def inj (f a : Nat) : Formula :=
  .all (.all (.all (.imp (.mem 2 (a+3)) (.imp (.mem 1 (a+3))
    (.imp (edge (f+3) 2 0) (.imp (edge (f+3) 1 0) (.eq 2 1)))))))
def le (a b : Nat) : Formula := ex (conj (func 0 (a+1) (b+1)) (inj 0 (a+1)))

@[simp] theorem subH {a b : Nat} : H s (sub a b) ↔ M.sub (s a) (s b) := by
  simp [sub, push, Sets.sub]

include z
@[simp] theorem pairH {t a b : Nat} :
    H s (pair t a b) ↔ s t = M.pair (s a) (s b) := by
  simp only [pair, allH, iffH, memH, disjH, eqH, push]
  exact ⟨fun h => z.ext _ _ (fun x => (h x).trans (z.pair_spec ..).symm),
    fun h x => by rw [h, z.pair_spec]⟩

@[simp] theorem opH {t a b : Nat} : H s (op t a b) ↔ s t = M.ordered (s a) (s b) := by
  simp [op, push, Sets.ordered, Sets.singleton]

@[simp] theorem edgeH {r x y : Nat} : H s (edge r x y) ↔ M.atPair (s r) (s x) (s y) := by
  simp [edge, push, Sets.atPair]

@[simp] theorem funcH {f a b : Nat} : H s (func f a b) ↔ M.Map (s f) (s a) (s b) := by
  simp only [func, rel, conjH, allH, impH, memH, exH, opH, edgeH, eqH, push]
  constructor
  · rintro ⟨h, k⟩
    have unique (x) (hx : M.mem x (s a)) (y) (hy : M.atPair (s f) x y) :
        y = M.app (s f) x := by
      obtain ⟨t, ht, ht'⟩ := k x hx
      exact (ht' y hy).trans (z.application _ _ _ ht ht').symm
    constructor
    · intro t ht
      obtain ⟨x, hx, y, _, rfl⟩ := h t ht
      exact ⟨x, hx, congrArg (M.ordered x) (unique x hx y ht)⟩
    intro x hx
    obtain ⟨y, hy, _⟩ := k x hx
    obtain ⟨u, _, v, hv, e⟩ := h _ hy
    obtain ⟨rfl, rfl⟩ := orderedEq.mp e
    rw [← unique x hx y hy]
    exact ⟨hv, hy⟩
  intro h
  constructor
  · intro t ht
    obtain ⟨x, hx, e⟩ := h.1 _ ht
    exact ⟨x, hx, _, (h.2 x hx).1, e⟩
  exact fun x hx => ⟨_, (h.2 x hx).2, fun _ hy => (val (graph h) hy).2⟩

@[simp] theorem leH {a b : Nat} : H s (le a b) ↔ M.AtMost (s a) (s b) := by
  simp only [le, exH, conjH, funcH, inj, allH, impH, memH, edgeH, eqH, push]
  constructor
  · rintro ⟨f, hf, hi⟩
    refine ⟨f, hf, fun x y hx hy e => hi x y _ hx hy (hf.2 _ hx).2 ?_⟩
    rw [e]
    exact (hf.2 _ hy).2
  rintro ⟨f, hf, hi⟩
  exact ⟨f, hf, fun x y _ hx hy h k =>
    hi x y hx hy ((val (graph hf) h).2.symm.trans (val (graph hf) k).2)⟩

end F
end IU611
