module

public import RootSubdivisionIdentity
public import Mathlib.Order.Sum.Order
public import Mathlib.Tactic.FinCases

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V W : Type u}

/-- The standard two-color witness for bipartiteness. -/
def BipartiteWitness (G : SimpleGraph V) : Prop :=
  ∃ color : V → Fin 2, ∀ x y, G.Adj x y → color x ≠ color y

/-- The predecessor-neighbor count is literal cardinality, even for arbitrary V. -/
def TwoEarlierOrder (G : SimpleGraph V) : Prop :=
  ∃ R : V → V → Prop, IsWellOrder V R ∧
    ∀ v, Cardinal.mk {w : V // G.Adj v w ∧ R w v} ≤ 2

def nextFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val+1) % m,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def prevFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m-1 else i.val-1,by split <;> have := i.isLt <;> omega⟩

theorem next_prev_fin {m : ℕ} (i : Fin m) : nextFin (prevFin i) = i := by
  apply Fin.ext
  change ((prevFin i).val + 1) % m = i.val
  have hi := i.isLt
  by_cases h : i.val = 0
  · simp only [prevFin,ite_eq_left h]
    rw [show m-1+1 = m by omega,Nat.mod_self,h]
  · simp only [prevFin,ite_eq_right h]
    rw [show i.val-1+1 = i.val by omega,Nat.mod_eq_of_lt hi]

theorem prev_ne_next_fin {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : prevFin i ≠ nextFin i := by
  intro h
  have hh : (if i.val = 0 then m-1 else i.val-1) = (i.val+1)%m := congrArg Fin.val h
  have hi := i.isLt
  by_cases h₀ : i.val = 0
  · rw [ite_eq_left h₀,h₀,Nat.mod_eq_of_lt (by omega : 0+1 < m)] at hh
    omega
  · rw [ite_eq_right h₀] at hh
    by_cases hL : i.val+1 < m
    · rw [Nat.mod_eq_of_lt hL] at hh; omega
    · rw [show i.val+1 = m by omega,Nat.mod_self] at hh; omega

/-- Literal finite cyclic enumeration of distinct vertices, with all cyclic
successor adjacencies and the standard minimum length three. -/
structure FinCycle (G : SimpleGraph V) (m : ℕ) where
  three_le : 3 ≤ m
  vert : Fin m ↪ V
  adj : ∀ i, G.Adj (vert i) (vert (nextFin i))

def ExactGirth (G : SimpleGraph V) (m : ℕ) : Prop :=
  Nonempty (FinCycle G m) ∧ ∀ k, Nonempty (FinCycle G k) → m ≤ k

namespace FinCycle
variable {G : SimpleGraph V} {m : ℕ}
def mem (C : FinCycle G m) (v : V) : Prop := v ∈ Set.range C.vert

theorem two_neighbors (C : FinCycle G m) {v : V} (hv : C.mem v) :
    ∃ a b, a ≠ b ∧ C.mem a ∧ C.mem b ∧ G.Adj v a ∧ G.Adj v b := by
  obtain ⟨i,rfl⟩ := hv
  have hpre := C.adj (prevFin i)
  rw [next_prev_fin] at hpre
  exact ⟨C.vert (prevFin i),C.vert (nextFin i),C.vert.injective.ne (prev_ne_next_fin C.three_le i),
    ⟨_,rfl⟩,⟨_,rfl⟩,hpre.symm,C.adj i⟩

theorem degreeTwo_contains_star (C : FinCycle G m) {a b : V}
    (ha : C.mem a) (hd : valency G a = 2) (hab : G.Adj a b) : C.mem b := by
  obtain ⟨x,y,hne,hx,hy,hax,hay⟩ := C.two_neighbors ha
  by_cases h : b = x
  · exact h.symm ▸ hx
  · have h' := degreeTwo_next_unique G hd hax.symm hab hay h hne.symm
    exact h'.symm ▸ hy

def map {H : SimpleGraph W} (f : G ↪g H) (C : FinCycle G m) : FinCycle H m :=
  ⟨C.three_le,C.vert.trans f.toEmbedding,fun i => f.toHom.map_adj (C.adj i)⟩

end FinCycle

theorem ExactGirth.ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} (h : ExactGirth G m) : ExactGirth H m := by
  obtain ⟨⟨w⟩,hl⟩ := h
  exact ⟨⟨w.map e.toEmbedding⟩,fun k ⟨v⟩ => hl k ⟨v.map e.symm.toEmbedding⟩⟩

theorem BipartiteWitness.ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : BipartiteWitness G) : BipartiteWitness H := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c ∘ e.symm,fun x y ha => hc (e.symm x) (e.symm y) (e.symm.toHom.map_adj ha)⟩

#print axioms FinCycle.degreeTwo_contains_star
#print axioms ExactGirth.ofIso

end IU.Root
