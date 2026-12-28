/-
First conflicting column. If one candidate is correct, the merged
preceding column is a total genuine oracle. The same jump query has
meaning even without any correct candidate.
-/
import IU42Conflict

set_option autoImplicit false
noncomputable section
namespace IUA42

abbrev MatchInput := ℕ × ℕ × ℕ

def boundary (y : Tape) (z : MatchInput) (j : ℕ) : Bool :=
  decide (z.1 < j) || clash y z.2.1 z.2.2 j

theorem reaches (y : Tape) (z : MatchInput) : ∃ j, boundary y z j = true :=
  ⟨z.1+1,by simp [boundary]⟩

def pivot (y : Tape) (z : MatchInput) := Nat.find (reaches y z)

theorem before {y : Tape} {p q n i : ℕ} (hi : i < pivot y (n,p,q)) :
    ¬ Conflict y p q i := by
  intro hc
  exact Nat.find_min (reaches y (n,p,q)) hi (by simp [boundary,(clash_iff y p q i).mpr hc])

theorem at_pivot {y : Tape} {p q n : ℕ} (hi : pivot y (n,p,q) ≤ n) :
    Conflict y p q (pivot y (n,p,q)) := by
  have h : boundary y (n,p,q) (pivot y (n,p,q)) = true := Nat.find_spec (reaches y _)
  simpa [boundary, Nat.not_lt.mpr hi,clash_iff] using h

def truth (x y : Tape) (p q j k : ℕ) : Bool :=
  bif j == 0 then x k else J y (query (merge p q) j k)

theorem truth_right {x y : Tape} {p q n j : ℕ} (hc : Correct x y n p ∨ Correct x y n q)
    (hj : j ≤ n) (hmin : ∀ i < j, ¬ Conflict y p q i) (k : ℕ) :
    truth x y p q j k = iter j x k := by
  cases j with
  | zero => simp [truth]
  | succ i =>
    have hi : i ≤ n := by omega
    have h := merge_column (hc.imp (fun h => h i hi) (fun h => h i hi)) (hmin i (by omega))
    simpa [truth] using h.jump k

def decideAt (x y : Tape) (p q j d : ℕ) : ℕ :=
  bif (d.unpair.2.unpair.1 == (truth x y p q j d.unpair.1).toNat) then p else q

theorem decideAt_right {x y : Tape} {p q n j d : ℕ} (hc : Correct x y n p ∨ Correct x y n q)
    (hj : j ≤ n) (hmin : ∀ i < j, ¬ Conflict y p q i) (he : Evidence y p q j d) :
    Correct x y n (decideAt x y p q j d) := by
  obtain ⟨k,v,w,rfl,hv,hw,hne⟩ := he
  simp only [decideAt,triple,Nat.unpair_pair,truth_right hc hj hmin]
  rcases hc with hp|hq
  · have hv' : v = (iter j x k).toNat :=
      Part.mem_unique hv (by simpa using hp j hj k)
    simpa [hv'] using hp
  · have hw' : w = (iter j x k).toNat :=
      Part.mem_unique hw (by simpa using hq j hj k)
    rw [← hw']
    simpa [hne] using hq

def duel (x y : Tape) (w : ℕ → ℕ) (z : MatchInput) : ℕ :=
  let j := pivot y z
  let p := z.2.1
  let q := z.2.2
  bif decide (j ≤ z.1) then decideAt x y p q j (w (triple p q j)) else merge p q

theorem duel_right {x y : Tape} {w : ℕ → ℕ} {p q n : ℕ}
    (hw : ∀ p q j, Conflict y p q j → Evidence y p q j (w (triple p q j)))
    (hc : Correct x y n p ∨ Correct x y n q) : Correct x y n (duel x y w (n,p,q)) := by
  dsimp only [duel]
  by_cases h : pivot y (n,p,q) ≤ n
  · rw [decide_eq_true h,Bool.cond_true]
    exact decideAt_right hc h (fun _ hi => before hi) (hw _ _ _ (at_pivot h))
  · rw [decide_eq_false h,Bool.cond_false]
    intro i hi
    exact merge_column (hc.imp (fun h => h i hi) (fun h => h i hi))
      (before (lt_of_le_of_lt hi (lt_of_not_ge h)))

end IUA42
