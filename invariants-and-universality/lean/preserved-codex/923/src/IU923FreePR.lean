import IU923Free
import IU923Code

/-! Syntactic primitive-recursive programs on pairs of synchronized prefix codes.
A prefix of length n suffices to output the entire prefix of length n.
No legality or definability hypothesis is used in these computations. -/

namespace IU923.PR

open Encodable (encode)

/-- In recursion state ((c,(i,m)),(k,b)), look up the entry of prefix c at
(i,(m,k)), incrementing the accumulator b just when the entry is free. -/
def rankStep : PR :=
  let c : PR := .comp .fst .fst
  let im : PR := .comp .snd .fst
  let k : PR := .comp .fst .snd
  let b : PR := .comp .snd .snd
  let j : PR := .pair (.comp .fst im) (.pair (.comp .snd im) k)
  ifZero (.comp nth (.pair c j)) (.comp .succ b) b

def rankProgram : PR := .recn .zero rankStep

theorem run_rankProgram (q : Q) (n i m k : ℕ) (hk : Nat.pair i (Nat.pair m k) < n) :
    run rankProgram (Nat.pair (Nat.pair (pre (cq q) n) (Nat.pair i m)) k) =
      freeRank q i m k := by
  induction k with
  | zero => simp [rankProgram, run_recn_zero, freeRank]
  | succ k ih =>
    have hk' := (Nat.pair_lt_pair_right i (Nat.pair_lt_pair_right m (Nat.lt_succ_self k))).trans hk
    rw [rankProgram, run_recn_succ, ← rankProgram, ih hk', freeRank_succ]
    simp [rankStep, hk', cq_pair_zero]
    split <;> simp

/-- Input (c,j) where j = (i,(m,k)). Output (i,(m,rank)). -/
def sourceProgram : PR :=
  let i : PR := .comp .fst .snd
  let mk : PR := .comp .snd .snd
  let m : PR := .comp .fst mk
  let k : PR := .comp .snd mk
  let rank : PR := .comp rankProgram (.pair (.pair .fst (.pair i m)) k)
  .pair i (.pair m rank)

theorem run_sourceProgram (q : Q) (n j : ℕ) (hj : j < n) :
    run sourceProgram (Nat.pair (pre (cq q) n) j) = sourceIndex q j := by
  rw [← Nat.pair_unpair j] at hj ⊢
  generalize j.unpair.1 = i at *
  generalize j.unpair.2 = t at *
  rw [← Nat.pair_unpair t] at hj ⊢
  rw [sourceIndex_pair]
  simp [sourceProgram, run_rankProgram q _ _ _ _ hj]

/-- The following programs take input ((c,d),j). Read the base prefix
at j, the second prefix at j, or the second prefix at the free source index. -/
def baseEntry : PR := .comp nth (.pair (.comp .fst .fst) .snd)

def sameEntry : PR := .comp nth (.pair (.comp .snd .fst) .snd)

def freeEntry : PR := .comp nth (.pair (.comp .snd .fst)
  (.comp sourceProgram (.pair (.comp .fst .fst) .snd)))

def overlayEntry : PR := ifZero baseEntry freeEntry baseEntry

def fillEntry : PR :=
  .pair (ifZero baseEntry (.comp .fst freeEntry) (.comp pred baseEntry)) (.comp .snd sameEntry)

theorem run_freeEntry (q : Q) (z : B) (n j : ℕ) (hj : j < n) :
    run freeEntry (Nat.pair (Nat.pair (pre (cq q) n) (pre z n)) j) = z (sourceIndex q j) := by
  simp [freeEntry, run_sourceProgram q n j hj, (sourceIndex_le q j).trans_lt hj]

theorem run_overlayEntry (q r : Q) (n j : ℕ) (hj : j < n) :
    run overlayEntry (Nat.pair (Nat.pair (pre (cq q) n) (pre (cq r) n)) j) =
      cq (overlay q r) j := by
  simp [overlayEntry, baseEntry, hj, run_freeEntry q _ n j hj, cq_overlay]

theorem run_fillEntry (q : Q) (x : W) (y : B) (n j : ℕ) (hj : j < n) :
    run fillEntry (Nat.pair (Nat.pair (pre (cq q) n) (pre (cp (x, y)) n)) j) =
      cp (fill q x, y) j := by
  simp [fillEntry, baseEntry, sameEntry, hj, run_freeEntry q _ n j hj, cp_fill]

/-- Collect f(a,0), ..., f(a,n-1) by prepending each new value. -/
def revTabulate (f : PR) : PR :=
  .recn .zero (.comp .succ (.pair (.comp f (.pair .fst (.comp .fst .snd))) (.comp .snd .snd)))

theorem run_revTabulate (f : PR) (a n : ℕ) :
    run (revTabulate f) (Nat.pair a n) =
      encode ((List.ofFn fun j : Fin n => run f (Nat.pair a j)).reverse) := by
  induction n with
  | zero => simp [revTabulate, run_recn_zero]
  | succ n ih =>
    rw [revTabulate, run_recn_succ, ← revTabulate, ih, List.ofFn_succ', List.concat_eq_append,
      List.reverse_concat]
    simp

def tabulate (f : PR) : PR := .comp (revMap ident) (revTabulate f)

theorem run_tabulate (f : PR) (a n : ℕ) :
    run (tabulate f) (Nat.pair a n) = pre (fun j => run f (Nat.pair a j)) n := by
  rw [tabulate, run_comp, run_revTabulate, run_revMap]
  have h : run ident = id := funext run_ident
  simp [h, pre]

/-- Evaluate the coordinate program at every position below the length
of the first component. -/
def synchronized (f : PR) : PR := .comp (tabulate f) (.pair ident (.comp length .fst))

theorem run_synchronized (f : PR) (c d e : B) (n : ℕ)
    (h : ∀ j < n, run f (Nat.pair (Nat.pair (pre c n) (pre d n)) j) = e j) :
    run (synchronized f) (Nat.pair (pre c n) (pre d n)) = pre e n := by
  simp only [synchronized, run_comp, run_pair, run_ident, run_fst, Nat.unpair_pair,
    run_length_pre, run_tabulate]
  have hpre (x y : B) (hx : ∀ j < n, x j = y j) : pre x n = pre y n :=
    congrArg encode (congrArg List.ofFn (funext fun j : Fin n => hx j j.isLt))
  exact hpre _ _ h

def overlayPrefix : PR := synchronized overlayEntry

def fillPrefix : PR := synchronized fillEntry

theorem run_overlayPrefix (q r : Q) (n : ℕ) :
    run overlayPrefix (Nat.pair (pre (cq q) n) (pre (cq r) n)) = pre (cq (overlay q r)) n :=
  run_synchronized _ _ _ _ _ (run_overlayEntry q r n)

theorem run_fillPrefix (q : Q) (x : W) (y : B) (n : ℕ) :
    run fillPrefix (Nat.pair (pre (cq q) n) (pre (cp (x, y)) n)) = pre (cp (fill q x, y)) n :=
  run_synchronized _ _ _ _ _ (run_fillEntry q x y n)

end IU923.PR
