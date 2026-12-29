import G53Boundary
import G53Branch

/-! The singular orbit consists of exactly the eventually-one rays.
To realize a prescribed head and tail, lift the group element realizing
the tail to the right section and, if necessary, follow by a root swap. -/

noncomputable section
namespace G53
namespace Tail

def drop (r : Ray) : Ray := fun i => r (i+1)
def ends (r : Ray) : Prop := ∃ n, ∀ i ≥ n, r i = true

theorem ends_drop (r : Ray) : ends (drop r) ↔ ends r := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n+1,?_⟩
    rintro (_|i) hi
    · omega
    · exact h i (Nat.le_of_succ_le_succ hi)
  · rintro ⟨n,h⟩
    exact ⟨n,fun i hi => h (i+1) (hi.trans (Nat.le_succ i))⟩

theorem pref_cons (r : Ray) (n : ℕ) : pref r (n+1) = r 0 :: pref (drop r) n := by
  unfold pref
  rw [List.ofFn_succ]
  rfl

theorem move_drop (g : Γ) (r : Ray) : drop (move g r) = move (sec g [r 0]) (drop r) := by
  apply ray_ext
  intro n
  have h := pref_move g r (n+1)
  obtain ⟨j,t,ht⟩ := split g (r 0)
  have h0 : run g [r 0] = [j] := by rw [ht,run_nil]
  rw [pref_cons,pref_cons] at h
  change _ = run g ([r 0] ++ pref (drop r) n) at h
  rw [run_append,h0] at h
  rw [pref_move]
  exact (List.cons.inj h).2

theorem gen_ends {s : Γ} (hs : Gen s) {r : Ray} (hr : ends r) : ends (move s r) := by
  obtain ⟨n,q⟩ := hr
  induction n generalizing s r with
  | zero =>
    have h : r = o := funext fun i => q i (Nat.zero_le i)
    subst r
    rcases hs with e|e
    · rw [← ends_drop,move_drop,e,sec_a,move_one]
      exact ⟨0,fun _ _ => rfl⟩
    · have fix : move s o = o := congrArg Subtype.val (shift_pole e)
      rw [fix]
      exact ⟨0,fun _ _ => rfl⟩
  | succ n ih =>
    rw [← ends_drop,move_drop]
    have tail : ∀ i ≥ n, drop r i = true := fun i t => q (i+1) (Nat.succ_le_succ t)
    have sub : sec s [r 0] = 1 ∨ Gen (sec s [r 0]) := by
      rcases hs with rfl|rfl|rfl|rfl <;> cases (r 0) <;> simp [Gen]
    rcases sub with h|h
    · rw [h,move_one]
      exact ⟨n,tail⟩
    exact ih h tail

theorem moves_end (g : Γ) : ends (move g o) := by
  refine generated (P:=fun t => ends (move t o)) ?_ ?_ g
  · rw [move_one]
    exact ⟨0,fun _ _ => rfl⟩
  intro s hs h ih
  rw [move_mul]
  exact gen_ends hs ih

theorem lift (g : Γ) (i : Bool) : ∃ h : Γ, run h [true] = [i] ∧ sec h [true] = g := by
  obtain ⟨h,f,e⟩ := Rigid.project g
  cases i
  · exact ⟨a*h,by rw [run_mul,f true,run_a]; rfl,by rw [sec_mul,f true,sec_a,e,one_mul]⟩
  · exact ⟨h,f true,e⟩

theorem realize (r : Ray) (n : ℕ) (q : ∀ i ≥ n, r i = true) : r ∈ singular := by
  induction n generalizing r with
  | zero =>
    exact ⟨1,(move_one o).trans (funext fun i => (q i (Nat.zero_le i)).symm)⟩
  | succ n ih =>
    obtain ⟨g,e⟩ := ih (drop r) (fun i hi => q (i+1) (Nat.succ_le_succ hi))
    change move g o = drop r at e
    obtain ⟨h,u,w⟩ := lift g (r 0)
    refine ⟨h,ray_ext fun k => ?_⟩
    cases k with
    | zero => rfl
    | succ k =>
      rw [pref_move,pref_cons,pref_cons,← List.singleton_append,run_append]
      change run h [true] ++ run (sec h [true]) (pref o k) = _
      rw [u,w,← pref_move,e]
      rfl

end Tail

theorem singular_iff (p : Ray) : p ∈ singular ↔ ∃ n, ∀ i ≥ n, p i = true := by
  constructor
  · rintro ⟨g,rfl⟩
    exact Tail.moves_end g
  · rintro ⟨n,e⟩
    exact Tail.realize p n e

end G53
