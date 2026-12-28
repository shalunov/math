import SiteLadders

/-! A strictly increasing enumeration of the values at record times.
The record test uses just one bounded search through earlier inputs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites.Model
open scoped Classical

def AtRecord (g : ℕ → Ordinal.{u}) (n : ℕ) := ∀ m < n, g m < g n

theorem record_range {i : Ordinal.{u}} (g : ℕ → Ordinal.{u})
    (low : ∀ n, g n < i) (reach : ∀ t < i, ∃ n, t < g n) :
    ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧ (∀ n, f n < i) ∧
      (∀ t < i, ∃ n, t < f n) ∧
      ∀ y, (∃ m, AtRecord g m ∧ g m = y) ↔ ∃ n, f n = y := by
  have past (m : ℕ) := reach _ (low m)
  let r : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ m => Nat.find (past m))
  have step (n : ℕ) : g (r n) < g (r (n+1)) := Nat.find_spec (past (r n))
  have recs (n : ℕ) : AtRecord g (r n) := by
    cases n with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n =>
      intro m hm
      exact (le_of_not_gt (Nat.find_min (past (r n)) hm)).trans_lt (step n)
  have grows (n : ℕ) : n ≤ r n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      apply Nat.succ_le_of_lt
      apply ih.trans_lt
      by_contra! h
      rcases h.eq_or_lt with e|e
      · exact (step n).ne (congrArg g e.symm)
      · exact (step n).not_ge (recs n _ e).le
  have full (m : ℕ) (hm : AtRecord g m) : ∃ n, r n = m := by
    suffices ∀ n, m ≤ r n → ∃ k, r k = m from this m (grows m)
    intro n
    induction n with
    | zero => exact fun h => ⟨0, le_antisymm (Nat.zero_le m) h⟩
    | succ n ih =>
      intro h
      rcases le_or_gt m (r n) with prev|next
      · exact ih prev
      · exact ⟨n+1,le_antisymm (Nat.find_min' (past (r n)) (hm _ next)) h⟩
  refine ⟨fun n => g (r n),strictMono_nat_of_lt_succ step,fun _ => low _,?_,fun y => ?_⟩
  · intro t ht
    obtain ⟨m,hm⟩ := reach t ht
    rcases (grows m).eq_or_lt with eq|lt
    · exact ⟨m,hm.trans_eq (congrArg g eq)⟩
    · exact ⟨m,hm.trans (recs m _ lt)⟩
  · constructor
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨n,rfl⟩ := full m hm
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨r n,recs n,rfl⟩

end ClosedSites.Model
end
