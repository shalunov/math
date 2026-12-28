/-
A countable interval game (round n here is round n+1 in the text).
Each player-II word has 2(n+1) bits. We use two distinguished bits to
define the output real. This equivalent variant lets the random
counterplay repeat bits and makes its degree calculation transparent.
-/
import IU42Tables

open Set MeasureTheory IUA11.Game
set_option autoImplicit false
noncomputable section
namespace IUA42

theorem mArg {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f) (P : β → Prop) :
    MeasurableSet {x | P (f x)} :=
  (Set.to_countable {b | P b}).measurableSet.preimage hf

def name {α : Type} [Countable α] : α → ℕ := Classical.choose (Countable.exists_injective_nat α)
theorem name_inj {α : Type} [Countable α] : Function.Injective (@name α _) :=
  Classical.choose_spec (Countable.exists_injective_nat α)

def readName (α : Type) [Countable α] [Inhabited α] : ℕ → α :=
  Function.extend name id (fun _ => default)

@[simp] theorem read_name {α : Type} [Countable α] [Inhabited α] (a : α) :
    readName α (name a) = a := by
  unfold readName
  exact name_inj.extend_apply _ _ _

namespace IntervalGame

abbrev IV := ℕ × ℕ
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Reply (n : ℕ) := Bool × Bool × Word n × Word n
abbrev Menu (n : ℕ) := Reply n → IV
abbrev Offer (n : ℕ) := Bool × Menu n

def width (m : ℕ) : ℕ := (m+1)^2

theorem width_mono : Monotone width := fun _ _ h => Nat.pow_le_pow_left (Nat.succ_le_succ h) _
theorem width_large {k m : ℕ} (h : k ≤ m) : k ≤ width m :=
  le_trans (le_trans h (Nat.le_succ m)) (Nat.le_self_pow (by decide : 2 ≠ 0) _)

def InIV (v : ℕ) (I : IV) : Prop := I.1 ≤ v ∧ v ≤ I.2
def Hits (I : IV) (d c : ℕ) : Prop := ∃ v, InIV v I ∧ Near d c v

theorem Hits.mono {I : IV} {d e c : ℕ} (h : Hits I d c) (hde : d ≤ e) : Hits I e c :=
  let ⟨v,hv,hc⟩ := h
  ⟨v,hv,hc.mono hde⟩

def Good (n : ℕ) (u : Menu n) : Prop :=
  (∀ i, (u i).1 ≤ (u i).2) ∧
  ∀ i j, i ≠ j → (u i).2 + 6 * width n < (u j).1 ∨ (u j).2 + 6 * width n < (u i).1

theorem Good.unique {n : ℕ} {u : Menu n} (h : Good n u) {c : ℕ} {i j : Reply n}
    (hi : Hits (u i) (3 * width n) c) (hj : Hits (u j) (3 * width n) c) : i = j := by
  obtain ⟨s,⟨hs,hs'⟩,⟨hsc,hcs⟩⟩ := hi
  obtain ⟨t,⟨ht,ht'⟩,⟨htc,hct⟩⟩ := hj
  by_contra hne
  rcases h.2 i j hne with hsep|hsep <;> omega

def offer (n : ℕ) := readName (Offer n)
def reply (n : ℕ) := readName (Reply n)
@[simp] theorem offer_name {n : ℕ} (a : Offer n) : offer n (name a) = a := read_name _
@[simp] theorem reply_name {n : ℕ} (a : Reply n) : reply n (name a) = a := read_name _

def pMove (z : Play) (n : ℕ) := z (2*n)
def qMove (z : Play) (n : ℕ) := z (2*n+1)
def history (z : Play) (n : ℕ) := past z (2*n)
def chosen (n a b : ℕ) := (offer n a).2 (reply n b)
def selection (z : Play) (n : ℕ) := chosen n (pMove z n) (qMove z n)
def firstOut (z : Play) : Tape := fun n => (offer n (pMove z n)).1
def secondOut (z : Play) : Tape :=
  join (fun n => (reply n (qMove z n)).1) (fun n => (reply n (qMove z n)).2.1)
def result (z : Play) := join (firstOut z) (secondOut z)

def Legal (z : Play) : Prop := ∀ n, Good n (offer n (pMove z n)).2
def Safe (h : Tape → SeqNat) (z : Play) : Prop :=
  Late fun m => ∀ n ≥ m, ¬ Hits (selection z n) (width m) (h (result z) m)
def winSet (h : Tape → SeqNat) : Set Play := {z | Legal z ∧ ¬ Safe h z}

theorem measurable_result : Measurable result := by
  have hp (n : ℕ) : Measurable fun z => pMove z n := measurable_pi_apply _
  have hq (n : ℕ) : Measurable fun z => qMove z n := measurable_pi_apply _
  exact measurable_join (Measurable.of_eval fun n =>
    (measurable_of_countable fun a => (offer n a).1).comp (hp n))
    (measurable_join
      (Measurable.of_eval fun n => (measurable_of_countable fun b => (reply n b).1).comp (hq n))
      (Measurable.of_eval fun n => (measurable_of_countable fun b => (reply n b).2.1).comp (hq n)))

theorem measurable_winSet {h : Tape → SeqNat} (hh : Measurable h) :
    MeasurableSet (winSet h) := by
  have hg : MeasurableSet {z | Legal z} :=
    mAll fun n => mArg (f := fun z : Play => pMove z n) (measurable_pi_apply (2*n)) fun a => Good n (offer n a).2
  have hi (n : ℕ) : Measurable fun z => selection z n :=
    by
      have hv : Measurable fun z : Play => (pMove z n,qMove z n) :=
        (measurable_pi_apply (2*n)).prodMk (measurable_pi_apply (2*n+1))
      exact (measurable_of_countable fun v : ℕ × ℕ => chosen n v.1 v.2).comp hv
  have hs : MeasurableSet {z | Safe h z} := by
    unfold Safe Late
    refine mEx fun k => mAll fun m => (mConst (k ≤ m)).imp (mAll fun n =>
      (mConst (m ≤ n)).imp ?_)
    exact mArg ((hi n).prodMk ((measurable_pi_apply m).comp (hh.comp measurable_result)))
      fun v => ¬ Hits v.1 (width m) v.2
  exact hg.inter hs.compl

def roll (p q : ℕ → ℕ) : Play := fun i => if i%2 = 0 then p (i/2) else q (i/2)

@[simp] theorem p_roll (p q : ℕ → ℕ) (n : ℕ) : pMove (roll p q) n = p n := by
  unfold pMove roll
  rw [ite_eq_left (by omega),show 2*n/2 = n by omega]

@[simp] theorem q_roll (p q : ℕ → ℕ) (n : ℕ) : qMove (roll p q) n = q n := by
  unfold qMove roll
  rw [ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

@[simp] theorem hist_zero (z : Play) : history z 0 = [] := rfl
theorem hist_succ (z : Play) (n : ℕ) :
    history z (n+1) = history z n ++ [pMove z n,qMove z n] := by
  rw [history,show 2*(n+1) = 2*n+1+1 by omega,past_succ,past_succ,List.append_assoc]
  rfl

theorem follows_p {z : Play} {s : Strategy} (h : ∀ n, pMove z n = s (history z n)) :
    follows 0 s z := by
  intro i hi
  have he := h (i/2)
  rw [pMove,history,show 2*(i/2) = i by omega] at he
  exact he

theorem follows_q {z : Play} {s : Strategy}
    (h : ∀ n, qMove z n = s (history z n ++ [pMove z n])) : follows 1 s z := by
  intro i hi
  obtain ⟨n,rfl⟩ : ∃ n, i = 2*n+1 := ⟨i/2,by omega⟩
  rw [past_succ]
  exact h n

end IntervalGame
end IUA42
