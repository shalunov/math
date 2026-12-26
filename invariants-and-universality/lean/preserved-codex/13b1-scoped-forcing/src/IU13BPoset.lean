import IU13BStem

/-! The two orders and dense presentation of §13.B.1. -/
namespace IU13B
open scoped Classical
noncomputable section

structure Second where
  s : Stem
  H : Finset C

namespace Second

def Ext (F : C → C) (p q : Second) : Prop :=
  q.s.len ≤ p.s.len ∧ q.H ⊆ p.H ∧
  (∀ n < q.s.len, p.s.pad n = q.s.pad n) ∧
  ∀ n ≥ q.s.len, n < p.s.len → ∀ x ∈ q.H, ∀ i < n, bits (p.s.pad n x) i = F x i

theorem ext_refl (F : C → C) (p : Second) : p.Ext F p :=
  ⟨le_rfl, fun _ h => h, fun _ _ => rfl, fun _ h k => (Nat.not_lt.mpr h k).elim⟩

theorem Ext.trans {F : C → C} {p q u : Second} (a : p.Ext F q) (b : q.Ext F u) :
    p.Ext F u := by
  refine ⟨b.1.trans a.1, fun _ h => a.2.1 (b.2.1 h), fun n hn =>
    (a.2.2.1 n (hn.trans_le b.1)).trans (b.2.2.1 n hn), ?_⟩
  intro n lo hi x hx i h
  rcases lt_or_ge n q.s.len with k | k
  · rw [a.2.2.1 n k]
    exact b.2.2.2 n lo k x hx i h
  · exact a.2.2.2 n k hi x (b.2.1 hx) i h

theorem Ext.change {F F' : C → C} {p q : Second} (h : p.Ext F q)
    (e : ∀ x ∈ q.H, F x = F' x) : p.Ext F' q :=
  ⟨h.1, h.2.1, h.2.2.1, fun n lo hi x hx i k =>
    (h.2.2.2 n lo hi x hx i k).trans (congrFun (e x hx) i)⟩

theorem grow (F : C → C) (q : Second) (m : ℕ) :
    ∃ p : Second, p.Ext F q ∧ m ≤ p.s.len ∧ p.H = q.H := by
  choose f hf using fun n => interpolate n q.H F
  let s : Stem := ⟨max q.s.len m, fun n _ => if n < q.s.len then q.s.pad n else f n⟩
  have ge : q.s.len ≤ s.len := le_max_left _ _
  refine ⟨⟨s,q.H⟩, ⟨ge, fun _ h => h, ?_, ?_⟩, le_max_right _ _, rfl⟩
  · intro n h
    exact (s.pad_eq n (h.trans_le ge)).trans (ite_eq_left h)
  · intro n h k x hx i hi
    change bits (s.pad n x) i = _
    rw [s.pad_eq n k, show s.run n k = f n from ite_eq_right (Nat.not_lt.mpr h),
      hf n x hx, pack_read _ _ i hi]

theorem add (F : C → C) (q : Second) (x : C) :
    Ext F ⟨q.s, insert x q.H⟩ q :=
  ⟨le_rfl, Finset.subset_insert _ _, fun _ _ => rfl,
    fun _ h k => (Nat.not_lt.mpr h k).elim⟩

/-- A countable cover with a common extension for any finite subfamily of one piece. -/
theorem sigma_centered (F : C → C) :
    Countable Stem ∧ ∀ s : Stem, ∀ v : Finset Second, (∀ p ∈ v, p.s = s) →
      ∃ q : Second, ∀ p ∈ v, q.Ext F p := by
  refine ⟨inferInstance, fun s v hs => ⟨⟨s,v.biUnion Second.H⟩, ?_⟩⟩
  intro p hp
  have he := hs p hp
  refine ⟨le_of_eq (congrArg Stem.len he), fun x hx =>
    Finset.mem_biUnion.mpr ⟨p,hp,hx⟩, fun n _ => ?_, ?_⟩
  · exact congrArg (fun u : Stem => u.pad n) he.symm
  · intro n lo hi
    exact (Nat.not_lt.mpr (show s.len ≤ n from he ▸ lo) hi).elim

end Second

def Assignment.total (a : Assignment) (x : C) := (a.val x).getD (fun _ => false)

theorem Assignment.total_eq {a : Assignment} {x y : C} (h : a.val x = some y) :
    a.total x = y := by simp [Assignment.total, h]

def Assignment.join (a b : Assignment) : Assignment where
  val x := a.val x <|> b.val x
  small := by
    apply (a.small.union b.small).mono
    intro x h
    change a.val x ≠ none ∨ b.val x ≠ none
    by_contra! e
    exact h (by simp [e.1,e.2])
  fixed x hx := by simp [a.fixed x hx]

theorem Assignment.join_left (a b : Assignment) : (a.join b).Ext a := by
  intro x y h
  simp [join,h]

theorem Assignment.join_right {a b : Assignment}
    (agree : ∀ x y z, a.val x = some y → b.val x = some z → y = z) :
    (a.join b).Ext b := by
  intro x z h
  cases e : a.val x with
  | none => simp [join,e,h]
  | some y => simp [join,e,agree x y z e h]

structure R where
  a : Assignment
  b : Second
  ok : ∀ x ∈ b.H, a.val x ≠ none

namespace R

def Ext (p q : R) : Prop := p.a.Ext q.a ∧ p.b.Ext q.a.total q.b

theorem ext_refl (p : R) : p.Ext p :=
  ⟨fun _ _ h => h, Second.ext_refl _ _⟩

theorem data (p : R) {x : C} (hx : x ∈ p.b.H) : p.a.val x = some (p.a.total x) := by
  cases e : p.a.val x with
  | none => exact (p.ok x hx e).elim
  | some y => rw [Assignment.total_eq e]

theorem Ext.trans {p q u : R} (a : p.Ext q) (b : q.Ext u) : p.Ext u := by
  refine ⟨fun x y h => a.1 x y (b.1 x y h), ?_⟩
  have hb : q.b.Ext q.a.total u.b :=
    b.2.change (fun x hx => (Assignment.total_eq (b.1 x _ (u.data hx))).symm)
  exact (a.2.trans hb).change fun x hx => Assignment.total_eq (b.1 x _ (u.data hx))

end R
