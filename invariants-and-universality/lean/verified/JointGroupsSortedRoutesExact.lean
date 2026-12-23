module
public import JointGroupsSortedSignatureExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

inductive SortedRoute (P : SortedOperationSignature.{u}) (s : P.sorts) : P.sorts → ℕ → Prop where
  | start : SortedRoute P s s 0
  | append (f : P.Sym) (i : Fin (P.arity f)) {n : ℕ} :
      SortedRoute P s (P.input f i) n → SortedRoute P s (P.output f) (n+1)

def SortedReach (P : SortedOperationSignature.{u}) (s t : P.sorts) : Prop :=
  ∃ n, SortedRoute P s t n

def SortedReturns (P : SortedOperationSignature.{u}) : Prop :=
  ∃ (f : P.Sym) (i j : Fin (P.arity f)), i ≠ j ∧
    SortedReach P (P.output f) (P.input f i) ∧ SortedReach P (P.output f) (P.input f j)

abbrev IncomingSortEnd (P : SortedOperationSignature.{u}) (t : P.sorts) :=
  Σ f : P.Sym, { _i : Fin (P.arity f) // P.output f = t }

section Shortest
variable {P : SortedOperationSignature.{u}} (s : P.sorts)

def sortHeight (t : P.sorts) : ℕ :=
  if h : SortedReach P s t then Nat.find h else 0

theorem sortHeight_spec {t : P.sorts} (h : SortedReach P s t) :
    SortedRoute P s t (sortHeight s t) := by
  simpa only [sortHeight,dite_eq_left h] using Nat.find_spec h

theorem sortHeight_min {t : P.sorts} {n : ℕ} (hp : SortedRoute P s t n) :
    sortHeight s t ≤ n := by
  have h : SortedReach P s t := ⟨n,hp⟩
  simpa only [sortHeight,dite_eq_left h] using Nat.find_min' h hp

theorem sortHeight_root : sortHeight (P:=P) s s = 0 :=
  Nat.eq_zero_of_le_zero (sortHeight_min s SortedRoute.start)

theorem sortHeight_zero {t : P.sorts} (h : SortedReach P s t) (h0 : sortHeight s t = 0) :
    t = s := by
  have hp := sortHeight_spec s h
  rw [h0] at hp
  cases hp
  rfl

theorem route_incoming_exists {t : P.sorts} {n : ℕ} (hp : SortedRoute P s t (n+1)) :
    ∃ e : IncomingSortEnd P t, SortedRoute P s (P.input e.1 e.2.val) n := by
  cases hp with
  | append f i h => exact ⟨⟨f,⟨i,rfl⟩⟩,h⟩

theorem shortest_incoming_exists {t : P.sorts} (h : SortedReach P s t) (hne : t ≠ s) :
    ∃ e : IncomingSortEnd P t,
      SortedReach P s (P.input e.1 e.2.val) ∧ sortHeight s (P.input e.1 e.2.val) < sortHeight s t := by
  cases he : sortHeight s t with
  | zero => exact (hne (sortHeight_zero s h he)).elim
  | succ n =>
    have hp := sortHeight_spec s h
    rw [he] at hp
    obtain ⟨e,hr⟩ := route_incoming_exists s hp
    exact ⟨e,⟨n,hr⟩,Nat.lt_succ_of_le (sortHeight_min s hr)⟩

def treeIncoming (t : P.sorts) : Option (IncomingSortEnd P t) :=
  if h : SortedReach P s t ∧ t ≠ s then some (shortest_incoming_exists s h.1 h.2).choose else none

theorem treeIncoming_root : treeIncoming (P:=P) s s = none := by simp [treeIncoming]

theorem treeIncoming_real {t : P.sorts} (h : SortedReach P s t) (hne : t ≠ s) :
    ∃ e : IncomingSortEnd P t, treeIncoming s t = some e ∧
      SortedReach P s (P.input e.1 e.2.val) ∧ sortHeight s (P.input e.1 e.2.val) < sortHeight s t := by
  exact ⟨_,by simp only [treeIncoming,dite_eq_left (And.intro h hne)],(shortest_incoming_exists s h hne).choose_spec⟩
end Shortest

#print axioms treeIncoming_real
end
end IU.Root.Ch17.JointGroups
