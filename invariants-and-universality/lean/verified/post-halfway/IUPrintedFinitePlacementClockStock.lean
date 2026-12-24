import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function
open scoped Classical
noncomputable section

variable {m n : ℕ} (put : Fin m→Fin n)

def printedSelectedAt (r : ℕ) : Option (Fin m) :=
  if h : ∃ q,(put q).1=r then some h.choose else none

theorem printedSelectedAt_some (hi : Injective put) (r : ℕ) (q : Fin m) :
    printedSelectedAt put r=some q ↔ (put q).1=r := by
  constructor
  · intro h
    unfold printedSelectedAt at h
    split at h
    next H =>
      have l := Option.some.inj h
      exact l ▸ H.choose_spec
    next => contradiction
  · intro h
    have H : ∃ t,(put t).1=r := ⟨q,h⟩
    rw [printedSelectedAt,dite_eq_left H]
    exact congrArg some (hi (Fin.ext (H.choose_spec.trans h.symm)))

theorem printedSelectedAt_none (r : ℕ) :
    printedSelectedAt put r=none ↔ ∀ q,(put q).1≠r := by
  unfold printedSelectedAt
  split <;> simp_all

def printedLiveLevels (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun q=>(put q).1≤r

def printedLastLive (r : ℕ) : Option (Fin m) :=
  if h : (printedLiveLevels put r).Nonempty then some ((printedLiveLevels put r).max' h) else none

theorem printedLastLive_some (r : ℕ) (q : Fin m) :
    printedLastLive put r=some q ↔ (put q).1≤r ∧ ∀ p,(put p).1≤r→p≤q := by
  have hMember (p : Fin m) : p∈printedLiveLevels put r ↔ (put p).1≤r := by simp [printedLiveLevels]
  constructor
  · intro h
    unfold printedLastLive at h
    split at h
    next H =>
      have z := Option.some.inj h
      exact ⟨(hMember q).mp (z ▸ Finset.max'_mem _ H),fun p hp=>
        z ▸ Finset.le_max' _ _ ((hMember p).mpr hp)⟩
    next => contradiction
  · rintro ⟨h,g⟩
    have mem := (hMember q).mpr h
    have hN : (printedLiveLevels put r).Nonempty := ⟨q,mem⟩
    rw [printedLastLive,dite_eq_left hN]
    exact congrArg some ((Finset.max'_le _ _ _ (fun p hp=>g p ((hMember p).mp hp))).antisymm
      (Finset.le_max' _ _ mem))

theorem printedLastLive_none (r : ℕ) :
    printedLastLive put r=none ↔ ∀ q,r<(put q).1 := by
  unfold printedLastLive
  split
  next H =>
    have z : ¬∀ q,r<(put q).1 := by
      obtain ⟨q,hq⟩ := H
      have hp : (put q).1≤r := (Finset.mem_filter.mp hq).2
      exact fun h=>(Nat.not_lt_of_ge hp) (h q)
    simp [z]
  next H =>
    have z : ∀ q,r<(put q).1 := by
      intro q
      by_contra h
      exact H ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_not_gt h⟩⟩
    simp [z]

variable (hi : StrictMono put)

include hi in
theorem printedLastLive_at_selected (q : Fin m) :
    printedLastLive put (put q).1=some q :=
  (printedLastLive_some _ _ _).mpr ⟨le_rfl,fun _p hp=>hi.le_iff_le.mp hp⟩

theorem printedLastLive_repeats_at_gap (r : ℕ) (h : printedSelectedAt put (r+1)=none) :
    printedLastLive put (r+1)=printedLastLive put r := by
  have e : printedLiveLevels put (r+1)=printedLiveLevels put r := by
    ext q
    have hn := (printedSelectedAt_none put _).mp h q
    simp only [printedLiveLevels,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  simp only [printedLastLive,e]

theorem printedLastLive_zero_gap (h : printedSelectedAt put 0=none) :
    printedLastLive put 0=none := (printedLastLive_none _ _).mpr fun q=>
  Nat.pos_of_ne_zero ((printedSelectedAt_none _ _).mp h q)

include hi in
theorem printedSelectedAt_zero_index (q : Fin m) (h : (put q).1=0) :
    q.1=0 := by
  by_contra hq
  let p : Fin m := ⟨0,Nat.zero_lt_of_lt q.2⟩
  have lt : p<q := Nat.pos_of_ne_zero hq
  have q0 : (put p).1<(put q).1 := hi lt
  rw [h] at q0
  exact Nat.not_lt_zero _ q0

include hi in
theorem printedLastLive_before_first (q : Fin m) (j : ℕ)
    (h : (put q).1=j+1) (hz : q.1=0) :
    printedLastLive put j=none := by
  apply (printedLastLive_none _ _).mpr
  intro p
  have hq : q≤p := by change q.1≤p.1; simp [hz]
  have he : (put q).1≤(put p).1 := hi.monotone hq
  omega

include hi in
theorem printedLastLive_before_later (q : Fin m) (j : ℕ)
    (h : (put q).1=j+1) (hp : 0<q.1) :
    printedLastLive put j=some (⟨q.1-1,by omega⟩ : Fin m) := by
  let p : Fin m := ⟨q.1-1,by have h := q.2; omega⟩
  have lt : p<q := by change q.1-1<q.1; omega
  have hlt : (put p).1<(put q).1 := hi lt
  apply (printedLastLive_some _ _ _).mpr
  change (put p).1≤j ∧ ∀ w,(put w).1≤j→w≤p
  refine ⟨by omega,fun w hw=>?_⟩
  have hq : w<q := hi.lt_iff_lt.mp (by change (put w).1<(put q).1; omega)
  change w.1≤q.1-1
  change w.1<q.1 at hq
  omega

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedLastLive_before_later
