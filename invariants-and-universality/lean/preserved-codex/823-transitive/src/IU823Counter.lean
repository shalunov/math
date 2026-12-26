import IU823Fusion
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 260000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}


namespace Fusion
variable (s : Baire) (b : Tape)
def advance (i u : ℕ) :=
  let H := push u.unpair.1 (s u.unpair.1)
  let k := u.unpair.2
  Nat.pair (push H (move s H k (b i))) (size (pool s (idx H k (b i) + 1)))

def traceN (n : ℕ) := loop n (Nat.pair 0 (size (block (s 0)))) (advance s b)
def histN (n : ℕ) := (traceN s b n).unpair.1
def len (n : ℕ) := (traceN s b n).unpair.2
def fstMove (n : ℕ) := s (histN s b n)
def headN (n : ℕ) := push (histN s b n) (fstMove s b n)
def sndMove (n : ℕ) := move s (headN s b n) (len s b n) (b n)
def stage (n : ℕ) := idx (headN s b n) (len s b n) (b n) + 1
def cur (n : ℕ) :=
  cat (concat (run (histN s b)) (n+n)) (block (fstMove s b n))

theorem rounds : Rounds (histN s b) (fstMove s b) (sndMove s b) := by
  constructor
  · simp only [histN,traceN,loop_zero,Nat.unpair_pair]
  · intro n
    unfold histN traceN
    rw [loop_succ]
    simp only [advance,Nat.unpair_pair,sndMove,headN,fstMove,histN,len,traceN]

theorem len_succ (n : ℕ) : len s b (n+1) = size (pool s (stage s b n)) := by
  unfold len traceN
  rw [loop_succ]
  simp only [advance,Nat.unpair_pair,stage,headN,fstMove,histN,len,traceN]

theorem cur_spec (n : ℕ) : size (cur s b n) = len s b n ∧
    Pre (cur s b n) (pool s (len s b n)) := by
  induction n with
  | zero =>
    have e : len s b 0 = size (block (s 0)) := by
      simp only [len,traceN,loop_zero,Nat.unpair_pair]
    have hc : cur s b 0 = cat 0 (block (s 0)) := by
      simp only [cur,Nat.zero_add,concat_zero,fstMove,(rounds s b).zero]
    rw [e,hc]
    refine ⟨by simp,Pre.trans ?_ (monotone s (Nat.zero_le _))⟩
    change Pre (cat 0 (block (s 0))) (block (s 0))
    refine ⟨by simp,fun i hi => ?_⟩
    rw [size_cat] at hi
    rw [get_cat_ge (by simp) hi,size_zero,Nat.sub_zero]
  | succ n ih =>
    have h : Same (cur s b (n+1)) (pool s (stage s b n)) := by
      unfold cur
      rw [(rounds s b).word,show fstMove s b (n+1) =
        s (push (headN s b n) (sndMove s b n)) from
          congrArg s ((rounds s b).next n)]
      exact complete s (H:=headN s b n) (b:=b n) ih.1 ih.2
    rw [len_succ]
    exact ⟨h.1,h.2.trans (monotone s (progress s _))⟩

theorem fused : input (run (histN s b)) = common s := by
  funext i
  let n := i+1
  let p := run (histN s b)
  have h : Pre (concat p (n+n)) (pool s (len s b n)) :=
    (Pre.cat _ _).trans (cur_spec s b n).2
  have u : i < size (concat p (n+n)) := Nat.lt_of_lt_of_le (by dsimp [n]; omega)
    (concat_ge p _)
  rw [input_get p _ i u, common_get s (u.trans_le h.1)]
  exact congrArg digit (h.2 i u)

theorem given : witness (run (histN s b)) = b := by
  funext i
  rw [(rounds s b).answer,sndMove,move,label_send]

end Fusion
end IU823
