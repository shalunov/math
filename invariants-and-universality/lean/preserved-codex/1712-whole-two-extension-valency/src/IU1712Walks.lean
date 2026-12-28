import IU1712Ordinals
/-! The public weak walk of length n and the roster certificate at n+1. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (B : FiniteFrame N)

theorem emptyEq (h : EmptySet x) : x = von 0 :=
  ZFSet.ext fun z => ⟨fun hz => (h ⟨z,hz,rfl⟩).elim,fun hz => (notMem_empty _ hz).elim⟩

include B in
theorem walkSound (hX : X ∈ N) (n : ℕ) (w : Relative.Walk N X D (von n) x y) : Near N D x n y := by
  obtain ⟨j,_,f,_,s,g,⟨o,_,h,t⟩,last,adj⟩ := w
  rw [emptyEq h] at t
  rw [stepEq] at s
  have head := (coords g t).1
  have step (i : ℕ) (le : i ≤ n) : von i ∈ j := by
    rw [s,← von_succ]
    exact von_lt (Nat.lt_succ_of_le le)
  suffices ∀ i ≤ n, ∀ a, pair (von i) a ∈ f → Near N D x i a from this n le_rfl y last
  intro i
  induction i with
  | zero =>
    intro _ a e
    exact (g.2 _ head).unique e t
  | succ i ih =>
    intro le a e
    have l := Nat.le_of_succ_le le
    obtain ⟨b,hb,p⟩ := maps g (step i l)
    have d := ih l b p
    rcases adj _ (step i l) _ (step _ le) (stepEq.mpr rfl)
      b hb a (coords g e).2 p e with eq|edge
    · subst a
      exact .inl d
    · exact .inr ⟨b,B.down hX hb,d,edge⟩

theorem sequenceOf (d : Shape X D) (hx : x ∈ X) (n : ℕ) (h : Near N D x n y) :
    ∃ f : ℕ → ZFSet.{u}, f 0 = x ∧ f n = y ∧ (∀ i ≤ n, f i ∈ X) ∧
      ∀ i < n, f i = f (i+1) ∨ pair (f i) (f (i+1)) ∈ D := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => x,rfl,Eq.symm h,fun _ _ => hx,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have aux : ∃ b, Near N D x n b ∧ (b = y ∨ pair b y ∈ D) := by
      rcases h with h|⟨b,_,h,e⟩
      · exact ⟨_,h,.inl rfl⟩
      · exact ⟨_,h,.inr e⟩
    obtain ⟨b,near,last⟩ := aux
    obtain ⟨f,start,fin,inside,adj⟩ := ih near
    let g := fun i => if i ≤ n then f i else y
    have old (i : ℕ) (l : i ≤ n) : g i = f i := ite_eq_left l
    have new : g (n+1) = y := ite_eq_right (Nat.not_succ_le_self _)
    refine ⟨g,(old _ (Nat.zero_le _)).trans start,new,?_,?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|l
      · rw [new]
        exact last.elim (fun e => (fin.trans e) ▸ inside n le_rfl) (fun h => (d.ends h).2)
      · rw [old i (Nat.le_of_lt_succ l)]
        exact inside _ (Nat.le_of_lt_succ l)
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|l
      · rw [old _ le_rfl,fin,new]
        exact last
      · rw [old _ l.le,old _ l]
        exact adj _ l

include B in
theorem walkComplete (hX : X ∈ N) (d : Shape X D) (hx : x ∈ X) (n : ℕ)
    (h : Near N D x n y) : Relative.Walk N X D (von n) x y := by
  obtain ⟨f,start,fin,inside,adj⟩ := sequenceOf d hx n h
  let g (i : ULift.{u} (Fin (n+1))) := pair (von i.down.val) (f i.down.val)
  let W := ZFSet.range g
  have read {a b : ZFSet.{u}} (w : pair a b ∈ W) :
      ∃ i : Fin (n+1), a = von i.val ∧ b = f i.val := by
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp w
    exact ⟨i.down,pair_inj.mp hi.symm⟩
  have put (i : ℕ) (le : i ≤ n) : pair (von i) (f i) ∈ W :=
    ZFSet.mem_range_self (f := g) ⟨⟨i,Nat.lt_succ_of_le le⟩⟩
  refine ⟨_,B.nat (n+1),W,finite_range_mem B g (fun i => B.pairs (B.nat _)
    (B.down hX (inside _ (Nat.le_of_lt_succ i.down.isLt)))),stepEq.mpr rfl,⟨?_,?_⟩,
    ⟨_,von_lt (Nat.zero_lt_succ n),?_,start ▸ put _ (Nat.zero_le n)⟩,fin ▸ put n le_rfl,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact pair_mem_prod.mpr ⟨von_lt i.down.isLt,inside _ (Nat.le_of_lt_succ i.down.isLt)⟩
  · intro i hi
    obtain ⟨k,rfl⟩ := indexOf hi
    refine ⟨_,put k.val (Nat.le_of_lt_succ k.isLt),?_⟩
    intro t ht
    obtain ⟨j,e,rfl⟩ := read ht
    exact congrArg f (von_inj e).symm
  · rintro ⟨_,e,_⟩
    exact notMem_empty _ e
  · intro a _ b _ ab s _ t _ p q
    obtain ⟨i,rfl,rfl⟩ := read p
    obtain ⟨j,rfl,rfl⟩ := read q
    have e : j.val = i.val + 1 := von_inj (stepEq.mp ab)
    have l := Nat.le_of_lt_succ j.isLt
    rw [e] at l ⊢
    exact adj _ l

include B in
theorem walkIff (hX : X ∈ N) (d : Shape X D) (hx : x ∈ X) (hy : y ∈ X) (n : ℕ) :
    Relative.Walk N X D (von n) x y ↔ Steps N D (von (n+1)) x y :=
  (show Relative.Walk N X D (von n) x y ↔ Near N D x n y from
    ⟨walkSound B hX n,walkComplete B hX d hx n⟩).trans
      (steps_iff B (B.down hX hx) (B.down hX hy) n).symm

end IU1712.Join
end
