import IUYuSplitting

open Descriptive GaleStewartGame
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
open InvariantsUniversality.Chapter8.LocalSelection (enumBanCode enumBanCode_encode)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.ConeGame8111

namespace InvariantsUniversality.Chapter8.YuRawCone8114
noncomputable section

variable {q η : ℚ} {p : Player}

/- A strategy's move on a legal history of its turn. The fallback is
   used only for extending the coding function to arbitrary inputs. -/
private def lookupMove (S : Strategy (board q η) p) (s : List ℕ) : ℕ := by
  classical
  exact if h : s ∈ board q η ∧ IsPosition s p then (S ⟨s,h.1⟩ h.2).val else 0

private theorem lookupMove_eq (S : Strategy (board q η) p) (s : board q η)
    (h : IsPosition s.val p) : lookupMove S s.val = (S s h).val := by
  unfold lookupMove
  rw [dite_eq_left ⟨s.prop,h⟩]

private def action (S : Strategy (board q η) p) (a : ℕ → ℕ) (k : ℕ) (s : List ℕ) : ℕ :=
  if k % 2 = p.toNat then lookupMove S s else a (k/2)

private def history (S : Strategy (board q η) p) (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => history S a k ++ [action S a k (history S a k)]

private def simulate (S : Strategy (board q η) p) (a : ℕ → ℕ) : Stream' ℕ :=
  fun k => action S a k (history S a k)

private theorem simulate_take (S : Strategy (board q η) p) (a : ℕ → ℕ) (k : ℕ) :
    Stream'.take k (simulate S a) = history S a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stream'.take_succ', ih]; rfl

private theorem simulate_other (S : Strategy (board q η) p) (a : ℕ → ℕ)
    (k : ℕ) (h : k % 2 ≠ p.toNat) : simulate S a k = a (k/2) :=
  ite_eq_right h

private theorem simulate_own (S : Strategy (board q η) p) (a : ℕ → ℕ)
    (k : ℕ) (h : k % 2 = p.toNat) :
    simulate S a k = lookupMove S (Stream'.take k (simulate S a)) := by
  rw [simulate_take]
  exact ite_eq_left h

private theorem simulate_legal (S : Strategy (board q η) p) (a : ℕ → ℕ)
    (ha : ∀ k, k % 2 ≠ p.toNat → legal q η k (a (k/2))) :
    simulate S a ∈ Tree.body (board q η) := by
  apply Tree.mem_body_of_take 0
  intro k hk
  clear hk
  induction k with
  | zero => exact root_mem
  | succ k ih =>
    rw [Stream'.take_succ']
    by_cases h : k % 2 = p.toNat
    · let t : board q η := ⟨Stream'.take k (simulate S a), ih⟩
      have ht : IsPosition t.val p := by simpa only [t, IsPosition, Stream'.length_take] using h
      change t.val ++ [simulate S a k] ∈ board q η
      rw [simulate_own S a k h, lookupMove_eq S t ht]
      exact (S t ht).prop
    · rw [snoc, Stream'.length_take]
      refine ⟨ih, ?_⟩
      change legal q η k (simulate S a k)
      rw [simulate_other S a k h]
      exact ha k h

private theorem simulate_follows (S : Strategy (board q η) p) (a : ℕ → ℕ)
    (h : simulate S a ∈ Tree.body (board q η)) :
    Follows S ⟨simulate S a,h⟩ := by
  intro t v hv ht
  obtain ⟨hp,he⟩ := Stream'.Discrete.principalOpen_concat.mp hv
  have hp' : t.val = Stream'.take t.val.length (simulate S a) :=
    (Stream'.Discrete.principalOpen_iff_restrict _ _).mp hp
  change simulate S a t.val.length = v at he
  exact he.symm.trans ((simulate_own S a _ ht).trans
    ((congrArg (lookupMove S) hp'.symm).trans (lookupMove_eq S t ht)))

private theorem simulate_agree (S : Strategy (board q η) p) {a a' : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, a i = a' i) (k : ℕ) (hk : k ≤ 2*n) (ht : k%2 = p.toNat) :
    simulate S a k = simulate S a' k := by
  have he : history S a k = history S a' k := by
    clear ht
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [history, history, ih (by omega)]
      simp only [action, h (k/2) (by omega)]
  simp only [simulate,action,ht,ite_true,he]

private theorem zero_legal (q η : ℚ) (b : Tape) (k : ℕ) (hk : k%2 ≠ Player.zero.toNat) :
    legal q η k (tapeNat b (k/2)) := by
  simp only [Player.zero_toNat] at hk
  simp only [legal, show k ≠ 0 by omega, show k%2 = 1 by omega, ite_false, ite_true]
  exact ⟨b (k/2),rfl⟩

def playZero (S : Strategy (board q η) .zero) (b : Tape) : Tree.body (board q η) :=
  ⟨simulate S (tapeNat b), simulate_legal S _ (zero_legal q η b)⟩

theorem playZero_follows (S : Strategy (board q η) .zero) (b : Tape) :
    Follows S (playZero S b) :=
  simulate_follows S (tapeNat b) (playZero S b).prop

theorem playZero_x (S : Strategy (board q η) .zero) (b : Tape) :
    x (playZero S b).val = b := by
  funext n
  unfold x
  erw [readAt_eq]
  change bit (simulate S (tapeNat b) (2*n+1)) = b n
  rw [simulate_other S _ _ (by simp only [Player.zero_toNat]; omega),
    show (2*n+1)/2=n by omega]
  exact bit_inverse _

theorem playZero_ban (S : Strategy (board q η) .zero) {b b' : Tape} (n : ℕ)
    (h : ∀ i < n, b i = b' i) :
    ban (playZero S b).val n = ban (playZero S b').val n := by
  unfold ban
  erw [readAt_eq, readAt_eq]
  apply congrArg (unpack n)
  exact simulate_agree S (a := tapeNat b) (a' := tapeNat b')
    (n := n) (fun i hi => congrArg Bool.toNat (h i hi)) (2*n) le_rfl
    (by simp only [Player.zero_toNat]; omega)

/-- Reverse the history before pairing so that a new move needs one pairing. -/
private def revIndex : List ℕ → ℕ
  | [] => 0
  | a :: s => Nat.pair (revIndex s) a + 1

private theorem revIndex_injective : Function.Injective revIndex := by
  intro s t h
  induction s generalizing t with
  | nil => cases t <;> simp_all [revIndex]
  | cons a s ih =>
    cases t with
    | nil => simp [revIndex] at h
    | cons v t =>
      simp only [revIndex, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [ih h.1, h.2]

def historyIndex (s : List ℕ) : ℕ := revIndex s.reverse

theorem historyIndex_snoc (s : List ℕ) (a : ℕ) :
    historyIndex (s ++ [a]) = Nat.pair (historyIndex s) a + 1 := by
  simp [historyIndex,revIndex]

private def table (S : Strategy (board q η) p) (i : ℕ) : ℕ :=
  lookupMove S (Function.invFun historyIndex i)

private theorem table_history (S : Strategy (board q η) p) (s : List ℕ) :
    table S (historyIndex s) = lookupMove S s := by
  have hi : Function.Injective historyIndex :=
    fun _ _ h => List.reverse_injective (revIndex_injective h)
  rw [table, Function.leftInverse_invFun hi s]

/-- A zero bit records the complete natural-number action, including any ban. -/
def strategyCode (S : Strategy (board q η) p) : Tape :=
  fun k => decide (table S k.unpair.1 ≠ k.unpair.2)

theorem strategyCode_spec (S : Strategy (board q η) p) (s : board q η)
    (hs : IsPosition s.val p) (a : ℕ) :
    strategyCode S (Nat.pair (historyIndex s.val) a) = false ↔ a = (S s hs).val := by
  simp only [strategyCode, Nat.unpair_pair, table_history]
  rw [lookupMove_eq S s hs]
  by_cases h : (S s hs).val = a
  · subst a
    simp
  · simp [h, Ne.symm h]

theorem strategyCode_injective :
    Function.Injective (strategyCode (q := q) (η := η) (p := p)) := by
  intro S T h
  funext s hs
  apply Tree.ExtensionsAt.ext
  apply (strategyCode_spec T s hs _).mp
  rw [← h]
  exact (strategyCode_spec S s hs _).mpr rfl

private theorem table_recursive (S : Strategy (board q η) p) (b : Tape)
    (hc : physicalTapeReducesTo (strategyCode S) b) :
    ActualTotalRecursiveIn (tapeOracle b) (table S) := by
  let test := fun i a => (decide (table S i ≠ a)).toNat
  have htest (i a) : test i a = 0 ↔ a = table S i := by
    by_cases h : table S i = a
    · subst a
      simp [test]
    · simp [test, h, Ne.symm h]
  have hex (i) : ∃ a, test i a = 0 := ⟨table S i, (htest _ _).mpr rfl⟩
  have he : table S = fun i => Nat.find (hex i) := by
    funext i
    exact ((htest _ _).mp (Nat.find_spec (hex i))).symm
  rw [he]
  exact least_witness_recursive test hc hex

/-- The state stores the current round and the exact entire past. The
    strategy branch reads a single row of the original finite action table. -/
private theorem simulate_recursive (S : Strategy (board q η) p) (b : Tape)
    (hc : physicalTapeReducesTo (strategyCode S) b)
    (a : ℕ → ℕ) (ha : ActualTotalRecursiveIn (tapeOracle b) a) :
    ActualTotalRecursiveIn (tapeOracle b) (simulate S a) := by
  let move := fun i : ℕ => if i.unpair.1 % 2 = p.toNat then table S i.unpair.2
    else a (i.unpair.1 / 2)
  let advance := fun i : ℕ => Nat.pair (i.unpair.1 + 1) (Nat.pair i.unpair.2 (move i) + 1)
  let state := fun k => Nat.pair k (historyIndex (history S a k))
  have hr : ActualTotalRecursiveIn (tapeOracle b) move :=
    .branchEqConst p.toNat (.comp (.modConst (by decide)) .left)
      (.comp (table_recursive S b hc) .right) (.comp ha (.comp (.divideConst (by decide)) .left))
  have hs : ActualTotalRecursiveIn (tapeOracle b) advance :=
    .pair (.comp .succ .left) (.comp .succ (.pair .right hr))
  have hm (k : ℕ) : move (state k) = simulate S a k := by
    simp only [move, state, Nat.unpair_pair, table_history, simulate, action]
  have hi (k : ℕ) : (advance^[k]) (state 0) = state k := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold advance
      rw [hm]
      simp only [state, Nat.unpair_pair, history, historyIndex_snoc, simulate]
  have hit : ActualTotalRecursiveIn (tapeOracle b)
      (fun k => (advance^[k.unpair.2]) k.unpair.1) := recursiveIn_iterated_step hs
  have ht := ActualTotalRecursiveIn.comp hit (.pair (.const (state 0)) .id)
  simpa only [Function.comp_def, Nat.unpair_pair, hi, hm] using ActualTotalRecursiveIn.comp hr ht

private theorem readBits_recursive {b : Tape} {a r : ℕ → ℕ}
    (hr : ActualTotalRecursiveIn (tapeOracle b) r)
    (ha : ActualTotalRecursiveIn (tapeOracle b) a) :
    physicalTapeReducesTo (fun n => bit (readAt r (a n))) b := by
  have he : tapeNat (fun n => bit (readAt r (a n))) = fun n => r (a n) % 2 := by
    funext n
    simp only [tapeNat, readAt_eq, bit]
    rcases Nat.mod_two_eq_zero_or_one (r (a n)) with h | h <;> simp [h]
  change ActualTotalRecursiveIn (tapeOracle b) (tapeNat _)
  rw [he]
  exact .comp (.modConst (by decide)) (.comp hr ha)

theorem playZero_code (S : Strategy (board q η) .zero) (b : Tape)
    (h : physicalTapeReducesTo (strategyCode S) b) :
    ActualTotalRecursiveIn (tapeOracle b) (playZero S b).val ∧
    physicalTapeReducesTo (z (playZero S b).val) b := by
  have ht := simulate_recursive S b h (tapeNat b) (ActualTuringLe.refl b)
  exact ⟨ht, readBits_recursive (a := fun n => 2*(n+1)) ht (.comp (.mulConst 2) .succ)⟩

/- When the strategy belongs to I, the opposing stream begins with a
   single ban. Later entries are the actual joint bit and ban codes. -/
private def opposingMoves (b : Tape) (B : ℕ → ClopenCode) : ℕ → ℕ
  | 0 => Encodable.encode (B 0)
  | n+1 => reply (b n) (B (n+1))

private theorem opposingMoves_recursive (b : Tape) (B : ℕ → ClopenCode)
    (hB : ActualTotalRecursiveIn (tapeOracle b) (fun n => Encodable.encode (B n))) :
    ActualTotalRecursiveIn (tapeOracle b) (opposingMoves b B) := by
  have hb : ActualTotalRecursiveIn (tapeOracle b) (tapeNat b) := ActualTuringLe.refl b
  have he : opposingMoves b B = fun n => if n = 0 then Encodable.encode (B n)
      else 2 * Encodable.encode (B n) + tapeNat b n.pred := by
    funext n
    cases n with
    | zero => rfl
    | succ n => rw [ite_eq_right (Nat.succ_ne_zero _)]; rfl
  rw [he]
  exact .branchZero .id hB (.sum (.comp (.mulConst 2) hB) (.comp hb .pred))

private theorem opposingMoves_legal (b : Tape) (B : ℕ → ClopenCode)
    (hB : ∀ n, fairHaar (B n).carrier ≤ cap q η n) (k : ℕ) (hk : k%2 ≠ Player.one.toNat) :
    legal q η k (opposingMoves b B (k/2)) := by
  simp only [Player.one_toNat] at hk
  by_cases h0 : k=0
  · subst k
    exact ⟨B 0, rfl, hB 0⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = 2*(n+1) := ⟨k/2-1,by omega⟩
  rw [legal_reply, show 2*(n+1)/2=n+1 by omega]
  exact ⟨b n, B (n+1), rfl, hB _⟩

private theorem opposingMoves_read (S : Strategy (board q η) .one)
    (b : Tape) (B : ℕ → ClopenCode) (n : ℕ) :
    readAt (simulate S (opposingMoves b B)) (2*n) = opposingMoves b B n := by
  erw [readAt_eq]
  rw [simulate_other S _ _ (by simp only [Player.one_toNat]; omega), show 2*n/2=n by omega]

theorem playOne_code (S : Strategy (board q η) .one) (b : Tape)
    (hb : physicalTapeReducesTo (strategyCode S) b) (B : ℕ → ClopenCode)
    (hB : ∀ n, fairHaar (B n).carrier ≤ cap q η n)
    (hr : ActualTotalRecursiveIn (tapeOracle b) (fun n => Encodable.encode (B n))) :
    ∃ r : Tree.body (board q η), Follows S r ∧ z r.val = b ∧ ban r.val = B ∧
      ActualTotalRecursiveIn (tapeOracle b) r.val ∧ physicalTapeReducesTo (x r.val) b := by
  have hl := simulate_legal S _ (opposingMoves_legal b B hB)
  have ht := simulate_recursive S b hb _ (opposingMoves_recursive b B hr)
  refine ⟨⟨_,hl⟩, simulate_follows S _ hl, ?_, ?_, ht,
    readBits_recursive (a := fun n => 2*n+1) ht (.sum (.mulConst 2) (.const 1))⟩
  · funext n
    exact (congrArg bit (opposingMoves_read S b B (n+1))).trans
      (reply_inverse n (b n) (B (n+1))).1
  · funext n
    refine (congrArg (unpack n) (opposingMoves_read S b B n)).trans ?_
    cases n with
    | zero => exact enumBanCode_encode _
    | succ n => exact (reply_inverse n _ _).2

end
end InvariantsUniversality.Chapter8.YuRawCone8114
