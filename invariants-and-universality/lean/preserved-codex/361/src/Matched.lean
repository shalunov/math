import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Set.Finite.Basic

/-! The comparison tree of §3.6.1. A list has its newest pair first.
The empty list belongs to the tree precisely when the closed atoms agree. -/
namespace SingleRows
open FirstOrder

abbrev Node := List (ℕ × ℕ)
variable {L : Language.{0,0}} {M N : L.Structure ℕ} {s t : Node}

abbrev Iso (M N : L.Structure ℕ) := @Language.Equiv L ℕ ℕ M N

def eval {k : ℕ} (M : L.Structure ℕ) (u : Fin k → ℕ) (t : L.Term (Fin k)) : ℕ :=
  letI := M
  t.realize u

def rel {k : ℕ} (M : L.Structure ℕ) (r : L.Relations k) (u : Fin k → ℕ) : Prop :=
  letI := M
  Language.Structure.RelMap r u

/-- All simultaneous substitutions from the matched tuple, including repetitions
and the empty substitution. Terms can be nested arbitrarily. -/
def Atomic (M N : L.Structure ℕ) (s : Node) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → ℕ), (∀ i, (u i, v i) ∈ s) →
    (∀ t w : L.Term (Fin k), eval M u t = eval M u w ↔ eval N v t = eval N v w) ∧
    (∀ (n : ℕ) (r : L.Relations n) (t : Fin n → L.Term (Fin k)),
      rel M r (eval M u ∘ t) ↔ rel N r (eval N v ∘ t))

theorem Atomic.pair (h : Atomic M N s) {a b x y : ℕ}
    (p : (a,b) ∈ s) (q : (x,y) ∈ s) : a = x ↔ b = y := by
  let u := fun i : Fin 2 => if i = 0 then a else x
  let v := fun i : Fin 2 => if i = 0 then b else y
  have m (i : Fin 2) : (u i, v i) ∈ s := by
    unfold u v
    split <;> assumption
  exact (h 2 u v m).1 (.var 0) (.var 1)

private theorem missing (u : List ℕ) : ∃ a, a ∉ u := by
  simpa using u.toFinset.exists_notMem

noncomputable def mex (u : List ℕ) : ℕ := Nat.find (missing u)

theorem mex_notMem (u : List ℕ) : mex u ∉ u := Nat.find_spec (missing u)

theorem mem_of_lt_mex {u : List ℕ} {a : ℕ} (h : a < mex u) : a ∈ u := by
  by_contra hn
  exact (Nat.not_le_of_lt h) (Nat.find_min' (missing u) hn)

def Schedule : Node → Prop
  | [] => True
  | (x,y) :: s => Schedule s ∧
      if s.length % 2 = 0 then x = mex (s.map Prod.fst) else y = mex (s.map Prod.snd)

def Legal (M N : L.Structure ℕ) (s : Node) : Prop := Schedule s ∧ Atomic M N s

def Child (M N : L.Structure ℕ) (t s : Node) : Prop :=
  Legal M N t ∧ ∃ x y : ℕ, t = (x,y) :: s

def Branch (M N : L.Structure ℕ) (f : ℕ → Node) : Prop :=
  f 0 = [] ∧ ∀ n, Child M N (f (n+1)) (f n)

theorem legal_nil (h : Atomic M N []) : Legal M N [] := ⟨trivial, h⟩

theorem child_cons {x y : ℕ} (hs : Legal M N s) (ha : Atomic M N ((x,y)::s))
    (hp : if s.length % 2 = 0 then x = mex (s.map Prod.fst) else y = mex (s.map Prod.snd)) :
    Child M N ((x,y)::s) s := ⟨⟨⟨hs.1,hp⟩,ha⟩,x,y,rfl⟩

theorem child_legal (h : Child M N t s) : Legal M N t := h.1

theorem parent_legal (h : Child M N t s) : Legal M N s := by
  obtain ⟨⟨hc,ha⟩, x,y,rfl⟩ := h
  exact ⟨hc.1, fun k u v m => ha k u v fun i => List.mem_cons_of_mem _ (m i)⟩

/-- Freshness on the other side is forced by equality atoms, even if the
extension tests themselves permit repeated entries. -/
theorem child_fresh {x y : ℕ} (h : Child M N ((x,y)::s) s) :
    x ∉ s.map Prod.fst ∧ y ∉ s.map Prod.snd := by
  have eq : x ∈ s.map Prod.fst ↔ y ∈ s.map Prod.snd := by
    have same {a b} (q : (a,b) ∈ s) : a = x ↔ b = y :=
      h.1.2.pair (List.mem_cons_of_mem _ q) List.mem_cons_self
    constructor
    · intro hx
      obtain ⟨⟨a,b⟩,q,e⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨(a,b),q,(same q).mp e⟩
    · intro hy
      obtain ⟨⟨a,b⟩,q,e⟩ := List.mem_map.mp hy
      exact List.mem_map.mpr ⟨(a,b),q,(same q).mpr e⟩
  have next := h.1.1.2
  rw [← eq]
  apply and_self_iff.mpr
  split at next
  · rw [next]
    exact mex_notMem _
  · rw [eq, next]
    exact mex_notMem _

end SingleRows
