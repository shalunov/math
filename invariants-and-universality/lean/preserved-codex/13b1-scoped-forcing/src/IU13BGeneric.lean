import IU13BPoset
import IU13BRead

namespace IU13B
open scoped Classical
noncomputable section

structure Stock where
  A : Set Assignment
  merge : ∀ a ∈ A, ∀ b ∈ A,
    (∀ x y z, a.val x = some y → b.val x = some z → y = z) → a.join b ∈ A
  extend : ∀ a ∈ A, ∀ x, (∃ b ∈ A, b.val x ≠ none) → ∃ b ∈ A, b.Ext a ∧ b.val x ≠ none

namespace Stock
variable (S : Stock)
def Old (x : C) := ∃ a ∈ S.A, a.val x ≠ none
def pool := {p : R | p.a ∈ S.A}
def Dense (D : Set R) := ∀ p ∈ S.pool, ∃ q ∈ S.pool, q.Ext p ∧ q ∈ D
def Decide (p : R) := {q : R | q.Ext p ∨ ¬∃ t ∈ S.pool, t.Ext q ∧ t.Ext p}

theorem long_dense (n : ℕ) : S.Dense {p | n < p.b.s.len} := by
  intro p hp
  obtain ⟨b, hb, h, e⟩ := Second.grow p.a.total p.b (n+1)
  exact ⟨⟨p.a,b, by rw [e]; exact p.ok⟩, hp, ⟨fun _ _ h => h,hb⟩, h⟩

theorem commit_dense {x : C} (hx : S.Old x) : S.Dense {p | x ∈ p.b.H} := by
  intro p hp
  obtain ⟨b, hb, he, hx⟩ := S.extend p.a hp x hx
  have mem (z : C) (hz : z ∈ insert x p.b.H) : b.val z ≠ none := by
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact hx
    · rw [he z _ (p.data h)]
      simp
  exact ⟨⟨b,⟨p.b.s, insert x p.b.H⟩,mem⟩, hb,
    ⟨he, Second.add _ _ _⟩, Finset.mem_insert_self _ _⟩

theorem decide_dense (p : R) : S.Dense (S.Decide p) := by
  intro q hq
  by_cases e : ∃ t ∈ S.pool, t.Ext q ∧ t.Ext p
  · obtain ⟨t,ht,a,b⟩ := e
    exact ⟨t, ht, a, Or.inl b⟩
  · exact ⟨q,hq,q.ext_refl,Or.inr e⟩

/-- Only the three families of dense sets needed for this readback. -/
structure Meets (G : Set R) : Prop where
  old : G ⊆ S.pool
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ t ∈ G, t.Ext p ∧ t.Ext q
  up : ∀ ⦃p q⦄, p ∈ G → q ∈ S.pool → p.Ext q → q ∈ G
  long : ∀ n, ∃ p ∈ G, n < p.b.s.len
  commit : ∀ x, S.Old x → ∃ p ∈ G, x ∈ p.b.H
  decide : ∀ p ∈ S.pool, ∃ q ∈ G, q ∈ S.Decide p

end Stock

def R.Test (p : R) (r : Stream) : Prop :=
  (∀ n < p.b.s.len, p.b.s.pad n = r n) ∧
  (∀ x y, p.a.val x = some y → g r x = y) ∧
  ∀ x ∈ p.b.H, ∀ n ≥ p.b.s.len, ∀ i < n, bits (r n x) i = g r x i

namespace Stock
variable {S : Stock} {G : Set R} {r : Stream}

/-- The stronger condition uses the longer stem, both graphs and both finite sets. -/
theorem compatible_of_le {p q : R} (hp : p ∈ S.pool) (hq : q ∈ S.pool)
    (a : p.Test r) (b : q.Test r) (hl : q.b.s.len ≤ p.b.s.len) :
    ∃ t ∈ S.pool, t.Ext p ∧ t.Ext q := by
  have e : (p.a.join q.a).Ext q.a :=
    Assignment.join_right fun x y z h k => (a.2.1 x y h).symm.trans (b.2.1 x z k)
  have ok (x : C) (hx : x ∈ p.b.H ∪ q.b.H) : (p.a.join q.a).val x ≠ none := by
    rcases Finset.mem_union.mp hx with h | h
    · rw [p.a.join_left q.a x _ (p.data h)]
      simp
    · rw [e x _ (q.data h)]
      simp
  refine ⟨⟨p.a.join q.a, ⟨p.b.s,p.b.H ∪ q.b.H⟩,ok⟩, S.merge _ hp _ hq
    (fun x y z h k => (a.2.1 x y h).symm.trans (b.2.1 x z k)),
    ⟨p.a.join_left q.a, le_rfl, Finset.subset_union_left, fun _ _ => rfl,
      fun _ h k => (Nat.not_lt.mpr h k).elim⟩,
    ⟨e,hl,Finset.subset_union_right,fun n h =>
      (a.1 n (h.trans_le hl)).trans (b.1 n h).symm, ?_⟩⟩
  intro n lo hi x hx i k
  change bits (p.b.s.pad n x) i = _
  rw [a.1 n hi, b.2.2 x hx n lo i k, b.2.1 _ _ (q.data hx)]

theorem compatible {p q : R} (hp : p ∈ S.pool) (hq : q ∈ S.pool)
    (a : p.Test r) (b : q.Test r) : ∃ t ∈ S.pool, t.Ext p ∧ t.Ext q := by
  rcases le_total q.b.s.len p.b.s.len with h | h
  · exact compatible_of_le hp hq a b h
  obtain ⟨t, ht, u, v⟩ := compatible_of_le hq hp b a h
  exact ⟨t,ht,v,u⟩

namespace Meets
variable (f : S.Meets G)

def stream (f : S.Meets G) : Stream := fun n => (f.long n).choose.b.s.pad n

include f

theorem stem {p : R} (hp : p ∈ G) (n : ℕ) (hn : n < p.b.s.len) :
    p.b.s.pad n = f.stream n := by
  obtain ⟨t,_,ht,hq⟩ := f.directed hp (f.long n).choose_spec.1
  exact (ht.2.2.2.1 n hn).symm.trans (hq.2.2.2.1 n (f.long n).choose_spec.2)

theorem unique (u : Stream) (hu : ∀ p ∈ G, ∀ n < p.b.s.len, p.b.s.pad n = u n) :
    u = f.stream := by
  funext n
  obtain ⟨p,hp,hn⟩ := f.long n
  exact (hu p hp n hn).symm.trans (f.stem hp n hn)

theorem tail {p : R} (hp : p ∈ G) {x : C} (hx : x ∈ p.b.H)
    (n : ℕ) (lo : p.b.s.len ≤ n) (i : ℕ) (hi : i < n) :
    bits (f.stream n x) i = p.a.total x i := by
  obtain ⟨q,hq,hn⟩ := f.long n
  obtain ⟨t,ht,e,d⟩ := f.directed hp hq
  have h := hn.trans_le d.2.1
  rw [← f.stem ht n h]
  exact e.2.2.2.2 n lo h x hx i hi

theorem on_commitment {p : R} (hp : p ∈ G) {x : C} (hx : x ∈ p.b.H) :
    g f.stream x = p.a.total x ∧ x ∈ K f.stream p.b.s.len := by
  constructor
  · exact g_of_eventual fun i => ⟨max p.b.s.len (i+1), fun n hn =>
      f.tail hp hx n (le_max_left _ _ |>.trans hn) i (le_max_right _ _ |>.trans hn)⟩
  · intro n hn l hl i hi
    exact (f.tail hp hx l (hn.trans hl) i (hi.trans_le hl)).trans (f.tail hp hx n hn i hi).symm

theorem assigned {p : R} (hp : p ∈ G) (x y : C) (hx : p.a.val x = some y) :
    g f.stream x = y := by
  obtain ⟨q,hq,k⟩ := f.commit x ⟨p.a, f.old hp, by rw [hx]; simp⟩
  obtain ⟨t,ht,e,d⟩ := f.directed hp hq
  exact (f.on_commitment ht (d.2.2.1 k)).1.trans (Assignment.total_eq (e.1 x y hx))

theorem test {p : R} (hp : p ∈ G) : p.Test f.stream :=
  ⟨f.stem hp, f.assigned hp, fun _ hx n hn i hi =>
    (f.tail hp hx n hn i hi).trans (congrFun (f.on_commitment hp hx).1.symm i)⟩

theorem member_iff {p : R} (hp : p ∈ S.pool) : p ∈ G ↔ p.Test f.stream := by
  refine ⟨f.test, fun h => ?_⟩
  obtain ⟨q,hq,e | e⟩ := f.decide p hp
  · exact f.up hq hp e
  · exact (e (compatible (f.old hq) hp (f.test hq) h)).elim

theorem fixed (x : C) (hx : E x) : g f.stream x = fun _ => false := by
  obtain ⟨p,hp,_⟩ := f.long 0
  exact f.assigned hp x _ (p.a.fixed x hx)

theorem cover {x : C} (hx : S.Old x) :
    ∃ j, x ∈ K f.stream j ∧ h f.stream j x = g f.stream x := by
  obtain ⟨p,hp,k⟩ := f.commit x hx
  have hk := (f.on_commitment hp k).2
  exact ⟨_,hk,h_eq_g hk⟩

/-- The union of the assignments really is the graph of the decoded function
on the old inputs, even before choosing an enumeration of the filter. -/
theorem union_graph (x y : C) :
    (∃ p ∈ G, p.a.val x = some y) ↔ S.Old x ∧ g f.stream x = y := by
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨⟨p.a,f.old hp,by rw [e]; simp⟩, f.assigned hp x y e⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨p,hp,k⟩ := f.commit x hx
    exact ⟨p,hp,by rw [(f.on_commitment hp k).1]; exact p.data k⟩

end Meets
end Stock
end
end IU13B
