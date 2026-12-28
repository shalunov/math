import IUBallClasses
/-!
The strict real-scale hypothesis for the union theorem, including
the finiteness of distance in the next graph. Pointwise conclusions
are expanded here into relations indexed by natural numbers.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

variable {H : SimpleGraph X} {E : X → X → Prop}

def RealChange (G H : SimpleGraph X) :=
  ∀ s : ℝ, 0 < s → ∃ t : ℝ, 0 ≤ t ∧
    ∀ x y, G.Reachable x y → (G.dist x y : ℝ) < s → Closed H t x y

omit [MeasurableSpace X] in
theorem change_iff : RealChange G H ↔ BoundedChange G H := by
  constructor
  · intro h n
    obtain ⟨t,_,l⟩ := h (n+1) (by positivity)
    refine ⟨⌈t⌉₊,?_⟩
    intro x y e
    obtain ⟨p,q⟩ := closed_nat.mpr e
    exact closed_ceil (l x y p (q.trans_lt (by simp)))
  · intro h s _
    obtain ⟨m,hm⟩ := h ⌈s⌉₊
    exact ⟨m,by positivity,fun x y p q =>
      closed_nat.mpr (hm x y (closed_ceil (r:=s) ⟨p,q.le⟩))⟩

omit [MeasurableSpace X] in
theorem inclusion_distance (h : G ≤ H) {x y : X} (p : G.Reachable x y) :
    H.Reachable x y ∧ H.dist x y ≤ G.dist x y := by
  have t := change_increases (inclusion_change h) p
  have step (r : ℕ) {z : X} (a : Near G r z y) : Near H r z y := by
    induction r generalizing z with
    | zero => exact near_zero.mpr (near_zero.mp a)
    | succ r ih =>
      rcases near_succ.mp a with e|⟨w,e,b⟩
      · exact near_succ.mpr (.inl e)
      · exact near_succ.mpr (.inr ⟨w,h e,ih b⟩)
  have a := step (G.dist x y) (z:=x) (by rw [Near,← p.coe_dist_eq_edist])
  rw [Near,← t.coe_dist_eq_edist,Nat.cast_le] at a
  exact ⟨t,a⟩

omit [MeasurableSpace X] in
theorem inclusion_real (h : G ≤ H) (s : ℝ) (x y : X) (p : G.Reachable x y)
    (q : (G.dist x y : ℝ) < s) : Closed H s x y := by
  obtain ⟨t,l⟩ := inclusion_distance h p
  exact ⟨t,(Nat.cast_le.mpr l).trans q.le⟩

def Everywhere (E : X → X → Prop) : Prop :=
  ∃ F : ℕ → X → X → Prop,
    (∀ n, Equivalence (F n) ∧ MeasurableSet {p : X × X | F n p.1 p.2} ∧
      (∀ x, {y | F n x y}.Finite) ∧ (∀ x y, F n x y → E x y)) ∧
    (∀ n m, n ≤ m → ∀ x y, F n x y → F m x y) ∧
    (∀ x y, E x y ↔ ∃ n, F n x y)

theorem everywhere_iff : Everywhere E ↔ Hyperfinite E := by
  constructor
  · rintro ⟨F,s,t,e⟩
    exact ⟨F,fun n => ⟨(s n).1,(s n).2.1,(s n).2.2.1⟩,fun n => t _ _ (Nat.le_succ n),e⟩
  · intro h
    obtain ⟨F,s,t,e⟩ := h.monotone_witness
    exact ⟨F,fun n => ⟨(s n).equiv,(s n).borel,(s n).finite,
      fun x y a => (e x y).mpr ⟨n,a⟩⟩,t,e⟩

variable [StandardBorelSpace X]

theorem real_change_union (Gs : ℕ → SimpleGraph X) (b : ∀ n, BG (Gs n))
    (c : ∀ n, RealChange (Gs n) (Gs (n+1)))
    (a : ∀ n, realAsdimB (Gs n) < ⊤) :
    Everywhere (fun x y => ∃ n, (Gs n).Reachable x y) := by
  apply everywhere_iff.mpr
  apply bounded_change_union Gs b (fun n => change_iff.mp (c n))
  intro n
  rw [← real_borel_eq (b n)]
  exact a n

end IUMedian
