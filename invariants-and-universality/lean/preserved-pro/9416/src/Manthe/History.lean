import Manthe.Cone
import LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Games
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Function MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open Descriptive Tree GaleStewartGame
open scoped Stream'.Discrete

namespace InvariantsUniversality.SmoothFiber9416

def actualMantheFullBoolTree : Descriptive.tree Bool :=
  ⟨Set.univ, by intro x a h; exact Set.mem_univ x⟩

def actualMantheFullNode (x : List Bool) : actualMantheFullBoolTree :=
  ⟨x, Set.mem_univ _⟩

theorem actualMantheFullBoolTree_pruned : Tree.IsPruned actualMantheFullBoolTree :=
  fun _ => ⟨⟨false, Set.mem_univ _⟩⟩

def actualMantheEvenOdd (a : Stream' Bool) : Cantor × Cantor :=
  (fun n => a.get (2*n), fun n => a.get (2*n+1))

def actualManthePlay (a b : Cantor) : Stream' Bool :=
  fun k => if k % 2 = 0 then a (k/2) else b (k/2)

theorem actualManthePlay_even (a b : Cantor) (n : ℕ) :
    (actualManthePlay a b).get (2*n) = a n := by
  have hm : (2*n)%2 = 0 := by omega
  have hd : (2*n)/2 = n := by omega
  simp only [actualManthePlay, Stream'.get, hm, ite_true, hd]

theorem actualManthePlay_odd (a b : Cantor) (n : ℕ) :
    (actualManthePlay a b).get (2*n+1) = b n := by
  have hm : (2*n+1)%2 ≠ 0 := by omega
  have hd : (2*n+1)/2 = n := by omega
  simp only [actualManthePlay, Stream'.get, ite_eq_right hm, hd]

theorem actualMantheEvenOdd_play (a b : Cantor) : actualMantheEvenOdd (actualManthePlay a b) = (a,b) := by
  exact Prod.ext (funext (actualManthePlay_even a b)) (funext (actualManthePlay_odd a b))

theorem actualMantheEvenOdd_continuous : Continuous actualMantheEvenOdd := by
  have hRead (n : ℕ) : Continuous (fun z : Stream' Bool => z.get n) :=
    continuous_apply n
  exact (continuous_pi (fun i => hRead (2*i))).prodMk (continuous_pi (fun i => hRead (2*i+1)))

def actualMantheNativeGame (W : Set (Cantor × Cantor)) : GaleStewartGame.Game Bool where
  tree := actualMantheFullBoolTree
  payoff := (actualMantheEvenOdd ∘ Subtype.val) ⁻¹' W

theorem actualMantheNativeGame_borelPayoff (W : Set (Cantor × Cantor)) (hW : MeasurableSet W) :
    MeasurableSet[borel _] (actualMantheNativeGame W).payoff := by
  let _ : MeasurableSpace (Tree.body actualMantheFullBoolTree) := borel _
  let _ : BorelSpace (Tree.body actualMantheFullBoolTree) := ⟨rfl⟩
  have h : Continuous (fun z : Tree.body actualMantheFullBoolTree => actualMantheEvenOdd z.val) :=
    actualMantheEvenOdd_continuous.comp continuous_subtype_val
  exact h.measurable hW

def actualMantheFirst : Player → Bool
  | .zero => true
  | .one => false

open scoped Classical in
noncomputable def actualMantheStrategyTable {p : Player}
    (S : Strategy actualMantheFullBoolTree p) (r : List Bool) : Bool :=
  if h : IsPosition r.reverse p then (S (actualMantheFullNode r.reverse) h).val else false

def actualMantheReplyPlay (p : Player) (s c : Cantor) : Stream' Bool :=
  match p with
  | .zero => actualManthePlay (coneGameReply true s c) c
  | .one => actualManthePlay c (coneGameReply false s c)

theorem actualMantheReplyPlay_take_even (p : Player) (s c : Cantor) (n : ℕ) :
    (actualMantheReplyPlay p s c).take (2*n) =
      (coneGamePlayedHistory (actualMantheFirst p) s c n).reverse := by
  induction n with
  | zero => cases p <;> rfl
  | succ n ih =>
    have hn : 2*(n+1) = 2*n+1+1 := by omega
    rw [hn, Stream'.take_succ', Stream'.take_succ', ih]
    cases p <;> simp only [actualMantheReplyPlay, actualMantheFirst, actualManthePlay_even,
      actualManthePlay_odd, coneGamePlayedHistory, List.reverse_cons, List.append_assoc, Bool.false_eq_true, ↓reduceIte]

theorem actualMantheReplyPlay_take_odd_for_second (s c : Cantor) (n : ℕ) :
    (actualMantheReplyPlay .one s c).take (2*n+1) =
      (c n :: coneGamePlayedHistory false s c n).reverse := by
  rw [Stream'.take_succ', actualMantheReplyPlay_take_even]
  simp only [actualMantheFirst, actualMantheReplyPlay, actualManthePlay_even, List.reverse_cons]

theorem actualMantheOwnMoveReadout {p : Player} (S : Strategy actualMantheFullBoolTree p)
    (s c : Cantor) (hs : ∀ r, s (reversedHistoryCode r) = actualMantheStrategyTable S r)
    (k : ℕ) (hk : IsPosition ((actualMantheReplyPlay p s c).take k) p) :
    (actualMantheReplyPlay p s c).get k =
      (S (actualMantheFullNode ((actualMantheReplyPlay p s c).take k)) hk).val := by
  have hTable : (actualMantheReplyPlay p s c).get k =
      s (reversedHistoryCode ((actualMantheReplyPlay p s c).take k).reverse) := by
    have hp : k % 2 = p.toNat := by
      simpa only [IsPosition, Stream'.length_take] using hk
    cases p with
    | zero =>
      have hN : k = 2*(k/2) := by
        simp only [Player.zero_toNat] at hp
        omega
      have he := congrArg (fun t => (actualMantheReplyPlay .zero s c).get t) hN
      have ht := congrArg (fun t => (actualMantheReplyPlay .zero s c).take t) hN
      rw [he, ht, actualMantheReplyPlay_take_even, List.reverse_reverse]
      rw [actualMantheReplyPlay, actualManthePlay_even]
      exact coneGameReply_is_history_strategy true s c (k/2)
    | one =>
      have hN : k = 2*(k/2)+1 := by
        simp only [Player.one_toNat] at hp
        omega
      have he := congrArg (fun t => (actualMantheReplyPlay .one s c).get t) hN
      have ht := congrArg (fun t => (actualMantheReplyPlay .one s c).take t) hN
      rw [he, ht, actualMantheReplyPlay_take_odd_for_second, List.reverse_reverse]
      rw [actualMantheReplyPlay, actualManthePlay_odd]
      exact coneGameReply_is_history_strategy false s c (k/2)
  rw [hTable, hs]
  let x := (actualMantheReplyPlay p s c).take k
  have hx : IsPosition x.reverse.reverse p := by rw [List.reverse_reverse]; exact hk
  unfold actualMantheStrategyTable
  rw [dite_eq_left hx]
  exact Strategy.eval_val_congr S S rfl _ _
    (congrArg actualMantheFullNode (List.reverse_reverse x)) hx

theorem actualMantheReplyPlay_compatible {p : Player}
    (S : Strategy actualMantheFullBoolTree p) (s c : Cantor)
    (hs : ∀ r, s (reversedHistoryCode r) = actualMantheStrategyTable S r) :
    actualMantheReplyPlay p s c ∈ Tree.body S.pre.subtree := by
  let play := actualMantheReplyPlay p s c
  intro v hv
  refine ⟨Set.mem_univ v, ?_⟩
  intro y a hPrefix hPos
  have hPr := Stream'.Discrete.principalOpen_mono hPrefix hv
  obtain ⟨hy,hA⟩ := Stream'.Discrete.principalOpen_concat.mp hPr
  have hY : y = play.take y.length :=
    (Stream'.Discrete.principalOpen_iff_restrict _ _).mp hy
  have hP : IsPosition (play.take y.length) p := by rwa [← hY]
  have hOwn := actualMantheOwnMoveReadout S s c hs y.length hP
  have hEq : actualMantheFullNode y = actualMantheFullNode (play.take y.length) := Subtype.ext hY
  have hS : (S (actualMantheFullNode y) hPos).val =
      (S (actualMantheFullNode (play.take y.length)) hP).val :=
    Strategy.eval_val_congr S S rfl _ _ hEq hPos
  apply Set.mem_singleton_iff.mpr
  apply Tree.ExtensionsAt.ext
  exact hA.symm.trans (hOwn.trans hS.symm)

end InvariantsUniversality.SmoothFiber9416
