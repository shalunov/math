import WindowReading1636

/-! Passage from arbitrary diagram relations and realizing graphs to
the original Boolean diagram and recorded points of Hosts.interval_bound. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {B C D : Name A} {p : A}

def diagAt (B C D : Name A) (t : Hosts.V) : Hosts.Diagram A where
  edge b x y := mem (pair (tag t) (pair (tag x) (tag y))) (if b then C else B)
  triple x y z := mem (pair (tag t) (pair (tag x) (pair (tag y) (tag z)))) D

theorem edge_read (V : Ultra A) (B C D : Name A) (t : Hosts.V) (b : Bool) (x y : Hosts.V) :
    Link (obj V (if b then C else B)) (obj V (tag t)) (obj V (tag x)) (obj V (tag y)) ↔
      V.holds ((diagAt B C D t).edge b x y) := by
  rw [Link,opair_at,edge_obj];rfl

theorem triple_read (V : Ultra A) (B C D : Name A) (t x y z : Hosts.V) :
    Test3 (obj V D) (obj V (tag t)) (obj V (tag x)) (obj V (tag y)) (obj V (tag z)) ↔
      V.holds ((diagAt B C D t).triple x y z) := by
  rw [Test3,opair_at,opair_at,edge_obj];rfl

theorem exclusions (h : ∀ V : Ultra A, V.holds p →
    Exclusion (obj V B) (obj V C) (obj V D)) (t : Hosts.V) :
    (diagAt B C D t).Excludes p := by
  intro q hq x y z w e f g k
  refine detected fun V v => False.elim ?_
  exact h V (V.up hq v) (obj V (tag t)) (V.up (tag_mem _) V.top) _ _ _ _
    ((edge_read V B C D t false x y).mpr (V.up e v))
    ((edge_read V B C D t true y z).mpr (V.up f v))
    ((edge_read V B C D t true y w).mpr (V.up g v))
    ((triple_read V B C D t x z w).mpr (V.up k v))

theorem readings {L : Hosts.Ladder} {s : Hosts.N → A} {t : Hosts.V} {a : Name A}
    (h : ∀ V : Ultra A, V.holds p → PatternAt (obj V B) (obj V C) (obj V D)
      (obj V (windows L)) (obj V (bitSet s)) (obj V (tag t)) (obj V a)) :
    ∃ b, Hosts.Recorded (diagAt B C D t) L p s b := by
  obtain ⟨b,k⟩ := address_indices a (q := p) (fun V hv => (h V hv).1)
  have e {q : A} (V : Ultra A) (r : V.holds q) (u : q ≤ p) {i j : Hosts.V}
      (m : q ≤ (b i).piece j) :
      Edge (obj V a) (obj V (tag i)) (obj V (tag j)) :=
    (edge_obj V ..).mpr (V.up ((le_inf u m).trans (k i j)) r)
  refine ⟨b,?_,?_⟩
  · intro q u i ξ d j hj bit x w ex ew
    refine detected fun V r => (edge_read V B C D t d x w).mp ?_
    have step := (h V (V.up u r)).2.1 _ _ _ (in_window V L i ξ j hj)
      _ _ (e V r u ex) (e V r u ew)
    have hd := V.up bit r
    cases d with
    | false =>
      apply step.1
      rw [mem_obj,bitSet_at]
      exact (V.neg _).mp hd
    | true =>
      apply step.2
      rw [mem_obj,bitSet_at]
      exact hd
  · intro q u i ξ j k hj hk lt bit x z w ex ez ew
    refine detected fun V r => (triple_read V B C D t x z w).mp ?_
    apply (h V (V.up u r)).2.2 _ _ _ _ (in_window V L i ξ j hj) (in_window V L i ξ k hk)
      (V.up (tag_in lt) V.top) _ _ _ _ (e V r u ex) (e V r u ez) (e V r u ew)
    rw [mem_obj,bitSet_at]
    exact (V.neg _).mp (V.up bit r)
end IU.Model1636.Extension
