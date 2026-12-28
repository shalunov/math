import IUStages
/-!
Pointwise increasing union theorem for graph path metrics. It is enough
to start the split count on each edge when that edge is present. Eventual
agreement then propagates along any fixed finite path.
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

variable {Gs : ℕ → SimpleGraph X} {d : ℕ → ℕ}

namespace CountSplits

variable (S : ∀ n, Stage (Gs n) (d (n+1)+1)) (step : ∀ n, Transition (S n) (S (n+1)))
include step

theorem edge_capture {x y : X} {k : ℕ} (a : (Gs k).Adj x y) :
    ∃ m, ∀ n ≥ m, (S n).out x y := by
  have near (n : ℕ) (hn : k ≤ n) : Near (Gs n) (S n).r x y := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact near_mono (show Near (Gs k) 1 x y by
        simp [Near,edist_eq_one_iff_adj.mpr a]) (S k).pos
    | succ n h ih => exact (step n x y ih).1
  let b (n : ℕ) := (S n).count x y
  have has : ∃ v : ℕ, ∃ n ≥ k, b n = v := ⟨b k,k,le_rfl,rfl⟩
  obtain ⟨m,hm,he⟩ := Nat.find_spec has
  have bound (n) (h : m ≤ n) : b n ≤ Nat.find has := by
    induction n, h using Nat.le_induction with
    | base => exact he.le
    | succ n h ih =>
      exact (step n x y (near n (hm.trans h))).2.trans (((S n).charge x y).1.trans ih)
  refine ⟨m,fun n hn => ?_⟩
  by_contra e
  have lt : b (n+1) < Nat.find has :=
    (step n x y (near n (hm.trans hn))).2.trans_lt (((S n).charge x y).2 e |>.trans_le (bound n hn))
  exact lt.not_ge (Nat.find_min' has ⟨n+1,hm.trans (hn.trans (Nat.le_succ n)),rfl⟩)

theorem capture {x y : X} {k : ℕ} (a : (Gs k).Reachable x y) :
    ∃ m, ∀ n ≥ m, (S n).out x y := by
  rw [reachable_iff_reflTransGen] at a
  induction a with
  | refl => exact ⟨0,fun n _ => ((S n).eqv 0).refl _⟩
  | tail _ l ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := edge_capture S step l
    exact ⟨max u v,fun n hn => ((S n).eqv 0).trans
      (hu _ ((le_max_left u v).trans hn)) (hv _ ((le_max_right u v).trans hn))⟩

end CountSplits

open CountSplits

omit [MeasurableSpace X] in
theorem inclusion_change {H : SimpleGraph X} (e : G ≤ H) : BoundedChange G H := by
  intro r
  refine ⟨r,?_⟩
  induction r with
  | zero => exact fun _ _ h => near_zero.mpr (near_zero.mp h)
  | succ r ih =>
    intro x y h
    rcases near_succ.mp h with a|⟨z,a,t⟩
    · exact near_succ.mpr (.inl a)
    · exact near_succ.mpr (.inr ⟨z,e a,ih _ _ t⟩)

omit [MeasurableSpace X] in
theorem change_increases {H : SimpleGraph X} (ch : BoundedChange G H) {x y : X}
    (e : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨t,ht⟩ := reach_iff.mp e
  obtain ⟨_,s⟩ := ch t
  exact near_reach (s x y ht)

variable [StandardBorelSpace X]

/-- No uniformity of the dimensions or of the growth of the diameter
bounds. The conclusion is an increasing sequence with finite classes
on the entire space, in the book's Weiss.Hyperfinite convention. -/
theorem bounded_change_union (Gs : ℕ → SimpleGraph X) (B : ∀ n, BG (Gs n))
    (ch : ∀ n, BoundedChange (Gs n) (Gs (n+1)))
    (a : ∀ n, asdimB (Gs n) < ⊤) :
    Hyperfinite (fun x y => ∃ n, (Gs n).Reachable x y) := by
  choose d hd using fun n => dimension_finite (a n)
  let T (n : ℕ) := Stage (Gs n) (d (n+1)+1)
  have walk (n : ℕ) (s : T n) : ∃ t : T (n+1), Transition s t :=
    transition (B (n+1)) (hd (n+1)) (ch n) s _
  choose f hf using walk
  obtain ⟨z⟩ := CountSplits.first (B 0) (hd 0) (d 1 + 1)
  let S (n : ℕ) := Nat.rec (motive:=T) z f n
  have step (n : ℕ) : Transition (S n) (S (n+1)) := hf n (S n)
  refine Hyperfinite.of_eventual (fun n => (S n).out)
    (fun n => (S n).out_finite (B n)) (fun n _ _ e => ⟨n,(S n).inside e⟩) ?_
  rintro x y ⟨k,h⟩
  exact capture (Gs:=Gs) (d:=d) S step h

theorem single_hyperfinite (B : BG G) (a : asdimB G < ⊤) : Hyperfinite G.Reachable := by
  have e := bounded_change_union (fun _ => G) (fun _ => B)
    (fun _ => inclusion_change le_rfl) (fun _ => a)
  simpa only [exists_const] using e

theorem increasing_union (Gs : ℕ → SimpleGraph X) (B : ∀ n, BG (Gs n))
    (inc : ∀ n, Gs n ≤ Gs (n+1)) (a : ∀ n, asdimB (Gs n) < ⊤)
    {E : X → X → Prop} (ex : ∀ x y, (∃ n, (Gs n).Reachable x y) ↔ E x y) :
    Hyperfinite E := by
  have h := bounded_change_union Gs B (fun n => inclusion_change (inc n)) a
  have e : (fun x y => ∃ n, (Gs n).Reachable x y) = E :=
    funext fun x => funext fun y => propext (ex x y)
  exact e ▸ h

end IUMedian
