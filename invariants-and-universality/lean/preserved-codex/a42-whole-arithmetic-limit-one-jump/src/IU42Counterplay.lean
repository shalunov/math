/-
Counterplay to an arbitrary first-player strategy. Two selected bits
give each of a and r back verbatim in the output. The remaining 2n bits
are read from block n. The last n are fresh fair bits, untouched in any
earlier round, even by a strategy reacting to all past replies.
-/
import IU42Second

open IUA11.Game
set_option autoImplicit false
noncomputable section
namespace IUA42.IntervalGame

def block (t : Tape) (n : ℕ) : Reply n :=
  (t (Nat.pair 0 n),t (Nat.pair 1 n),
    (fun i => t (Nat.pair 0 (Nat.pair n i.val))),
    (fun i => t (Nat.pair 1 (Nat.pair n i.val))))

def counter (t : Tape) (n : ℕ) := name (block t n)

def logI (s : Strategy) (t : Tape) : ℕ → List ℕ :=
  Nat.rec [] fun n p => p ++ [s p,counter t n]

def against (s : Strategy) (t : Tape) : Play :=
  roll (fun n => s (logI s t n)) (counter t)

theorem against_hist (s : Strategy) (t : Tape) (n : ℕ) :
    history (against s t) n = logI s t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist_succ,ih,against,p_roll,q_roll]
    rfl

theorem against_follows (s : Strategy) (t : Tape) : follows 0 s (against s t) := by
  apply follows_p
  intro n
  rw [against_hist,against,p_roll]

theorem second_against (s : Strategy) (a r : Tape) :
    secondOut (against s (join a r)) = join a r := by
  simp only [secondOut,against,q_roll,counter,reply_name,block,join_left,join_right]

theorem counter_use (n : ℕ) : FinUse fun t => counter t n := by
  have h₀ : FinUse (fun t : Tape => fun i : Fin n => t (Nat.pair 0 (Nat.pair n i.val))) :=
    FinUse.family fun i => FinUse.bit _
  have h₁ : FinUse (fun t : Tape => fun i : Fin n => t (Nat.pair 1 (Nat.pair n i.val))) :=
    FinUse.family fun i => FinUse.bit _
  exact ((FinUse.bit (Nat.pair 0 n)).prod
    ((FinUse.bit (Nat.pair 1 n)).prod (h₀.prod h₁))).post name

theorem logI_use (s : Strategy) (n : ℕ) : FinUse fun t => logI s t n := by
  induction n with
  | zero => exact FinUse.const []
  | succ n ih => exact (ih.prod (counter_use n)).post fun u => u.1 ++ [s u.1,u.2]

theorem against_map (s : Strategy) : FinMap fun t => firstOut (against s t) := by
  intro n
  simp only [firstOut,against,p_roll]
  exact (logI_use s n).post fun p => (offer n (s p)).1

theorem against_degree (s : Strategy) :
    ∃ d, ∀ a, Red d a → ∀ r, Same (result (against s (join a r))) (join a r) := by
  obtain ⟨d,hd⟩ := (against_map s).table
  refine ⟨d,fun a ha r => ?_⟩
  rw [result,second_against]
  exact ⟨join_red (hd _ (red_trans ha (left_red a r)) _ (red_refl _)) (red_refl _),right_red _ _⟩

theorem selection_meas (s : Strategy) (a : Tape) (n : ℕ) :
    Measurable fun r => selection (against s (join a r)) n := by
  have h : FinUse fun t => selection (against s t) n := by
    simp only [selection,against,p_roll,q_roll]
    exact ((logI_use s n).prod (counter_use n)).post fun v => chosen n (s v.1) v.2
  exact h.measurable.comp (measurable_join measurable_const measurable_id)

def mask {n : ℕ} (w : Word n) : Tape :=
  fun k => if k.unpair.1 = n then
    if hi : k.unpair.2 < n then w ⟨k.unpair.2,hi⟩ else false
  else false

def flipBy (b r : Tape) : Tape := fun k => Bool.xor (r k) (b k)

theorem mask_past {n m : ℕ} (w : Word n) (h : m < n) : mask w m = false := by
  have hm := Nat.unpair_left_le m
  simp [mask,show m.unpair.1 ≠ n by omega]

theorem mask_before {n m : ℕ} (w : Word n) (h : m < n) (i : ℕ) :
    mask w (Nat.pair m i) = false := by simp [mask,Nat.ne_of_lt h]

theorem mask_here {n : ℕ} (w : Word n) (i : Fin n) :
    mask w (Nat.pair n i.val) = w i := by simp [mask,i.isLt]

theorem logI_flip (s : Strategy) (a r : Tape) {n : ℕ} (w : Word n) {m : ℕ} (h : m ≤ n) :
    logI s (join a (flipBy (mask w) r)) m = logI s (join a r) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hc : counter (join a (flipBy (mask w) r)) m = counter (join a r) m := by
      simp [counter,block,flipBy,mask_past w (show m < n from h),mask_before w (show m < n from h)]
    change logI s _ m ++ [s (logI s _ m),counter _ m] =
      logI s _ m ++ [s (logI s _ m),counter _ m]
    rw [ih (by omega),hc]

theorem block_inj (a r : Tape) {n : ℕ} {v w : Word n}
    (he : block (join a (flipBy (mask v) r)) n = block (join a (flipBy (mask w) r)) n) :
    v = w := by
  funext i
  have h := congrArg (fun z : Reply n => z.2.2.2 i) he
  simp only [block,join_right,flipBy,mask_here] at h
  cases hbit : r (Nat.pair n i.val) <;> simpa [hbit] using h

theorem disjoint_flips (s : Strategy) (a r : Tape) {n c : ℕ} {v w : Word n}
    (hleg : Legal (against s (join a r)))
    (hv : Hits (selection (against s (join a (flipBy (mask v) r))) n) (3 * width n) c)
    (hw : Hits (selection (against s (join a (flipBy (mask w) r))) n) (3 * width n) c) :
    v = w := by
  have hg := hleg n
  simp only [selection,against,p_roll,q_roll,chosen,counter,reply_name,
    logI_flip s a r v le_rfl,logI_flip s a r w le_rfl] at hv hw hg
  exact block_inj a r (hg.unique hv hw)

end IUA42.IntervalGame
