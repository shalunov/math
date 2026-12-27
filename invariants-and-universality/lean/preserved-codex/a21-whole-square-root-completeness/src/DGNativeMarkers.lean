import DGNativeMirror
import NativeMarkers
namespace ToralAbC.Nested.DualGauge
open Symbolic Decoration
open ToralAbC.NativeMarkers (run bounded lastBreak)
abbrev BaseLetter := Fin (2^12)
def isBegin (u : Letter) := decide (u = beginMark)
def isEnd (u : Letter) := decide (u = endMark)
def terminalBase (w : List Letter) := ∃ x : BaseLetter, w.getLast? = some (Sum.inl x)

theorem init_residue (n : Nat) (a : Angle) : residue n a 0 0 = 0 := by
  have hq : 0 < 2^(n+1)*a.q := Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  simp [residue,Twist.offset,hq,j]

theorem last_residue (n : Nat) (a : Angle) :
    residue n a (a.q-1) (Twist.blocks n a.q-1) = 0 := by
  have hq := a.pos
  have hb : 0 < Twist.blocks n a.q := by
    unfold Twist.blocks
    exact Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  have h := actual_residue_pair n a 0 0 hq hb
  simp only [Nat.sub_zero, init_residue, true_and, Nat.zero_add] at h
  cases h with
  | inl h => exact h
  | inr h =>
    have hr : residue n a (a.q-1) (Twist.blocks n a.q-1) < a.q := Nat.mod_lt _ a.pos
    omega

theorem terminal_begin_break {w : List Letter} (h : terminalBase w) : lastBreak isBegin w := by
  intro u hu
  obtain ⟨x,hx⟩ := h
  rw [hx] at hu
  have he : Sum.inl x = u := Option.some.inj hu
  rw [← he]
  rfl

theorem terminal_end_run {w : List Letter} (h : terminalBase w) : run isEnd w.reverse = 0 := by
  obtain ⟨x,hx⟩ := h
  have hx' : w.reverse.head? = some (Sum.inl x) := by
    rw [← List.getLast?_reverse,List.reverse_reverse]
    exact hx
  cases hw : w.reverse with
  | nil => simp [hw] at hx'
  | cons y ys =>
    rw [hw] at hx'
    have he : y = Sum.inl x := Option.some.inj hx'
    simp [run,he,isEnd,endMark]

theorem actual_frame_first (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter)
    (hl : 2 ≤ l) (hw : w ≠ []) (hstop : terminalBase w) :
    run isBegin (block n a l m d w) = (a.q-residue n a m d)+run isBegin w := by
  exact NativeMarkers.run_frame isBegin beginMark endMark (by decide) (l-1) _ _ w (by omega)
    (NativeMarkers.run_lt_of_lastBreak _ _ (terminal_begin_break hstop) hw)

theorem actual_frame_last (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter)
    (hl : 2 ≤ l) (hw : w ≠ []) (hstop : terminalBase w) :
    run isEnd (block n a l m d w).reverse = residue n a m d := by
  have hRun := terminal_end_run hstop
  have ht : run isEnd w.reverse < w.reverse.length := by
    rw [hRun,List.length_reverse]
    exact List.length_pos_of_ne_nil hw
  have h := NativeMarkers.run_frame_tail isEnd beginMark endMark (by decide) (l-1)
    (a.q-residue n a m d) (residue n a m d) w (by omega) ht
  change run isEnd (block n a l m d w).reverse = _ at h
  simpa only [hRun,Nat.add_zero] using h

theorem actual_frame_anchor (n : Nat) (a : Angle) (l m d N i : Nat) (w : List Letter)
    (hl : 2 ≤ l) (hw : w ≠ []) (hstop : terminalBase w) (hbound : bounded isBegin N w) :
    (run isBegin ((block n a l m d w).drop i) = a.q+N) ↔
      (i = 0 ∧ residue n a m d = 0 ∧ run isBegin w = N) := by
  have h := NativeMarkers.frame_anchor isBegin beginMark endMark (by decide) (by decide)
    a.q N (l-1) (a.q-residue n a m d) (residue n a m d) i a.pos (Nat.sub_le _ _)
    w (by omega) (terminal_begin_break hstop) hw hbound
  have hs : a.q-residue n a m d = a.q ↔ residue n a m d = 0 := by
    have hp := a.pos
    omega
  rw [hs] at h
  exact h
private theorem terminal_append (v w : List Letter) (h : terminalBase w) :
    terminalBase (v++w) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,by rw [List.getLast?_append,hx]; rfl⟩

private theorem terminal_repeat {w : List Letter} (h : terminalBase w) {l : Nat}
    (hl : 0 < l) : terminalBase (repeatWord l w) := by
  induction l with
  | zero => omega
  | succ k ih =>
    change terminalBase (w ++ repeatWord k w)
    cases k with
    | zero => simpa [repeatWord] using h
    | succ k => exact terminal_append _ _ (ih (by omega))

private theorem terminal_frame (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter)
    (hl : 2 ≤ l) (h : terminalBase w) (hr : residue n a m d = 0) :
    terminalBase (block n a l m d w) := by
  simpa only [block,hr,Nat.sub_zero,List.replicate_zero,List.append_nil] using
    terminal_append (List.replicate a.q beginMark) _ (terminal_repeat h (by omega : 0 < l-1))

private theorem break_replicate (b : Letter) (t : Nat) (hb : isBegin b = false) :
    lastBreak isBegin (List.replicate t b) := by
  intro a ha
  rw [List.getLast?_replicate] at ha
  split at ha
  · contradiction
  · simpa only [← Option.some.inj ha] using hb

private theorem break_frame (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter)
    (hl : 2 ≤ l) (h : terminalBase w) :
    lastBreak isBegin (block n a l m d w) := by
  by_cases hr : residue n a m d = 0
  · exact terminal_begin_break (terminal_frame n a l m d w hl h hr)
  · intro u hu
    simp only [block,List.getLast?_append,List.getLast?_replicate,ite_eq_right hr] at hu
    have he : endMark = u := Option.some.inj hu
    rw [← he]
    decide

private theorem frame_bounded (n : Nat) (a : Angle) (l m d N : Nat) (w : List Letter)
    (hl : 2 ≤ l) (hw : w ≠ []) (hstop : terminalBase w) (hbound : bounded isBegin N w) :
    bounded isBegin (a.q+N) (block n a l m d w) := by
  have h0 : run isBegin w ≤ N := hbound 0
  have hbreak := terminal_begin_break hstop
  have hlt := NativeMarkers.run_lt_of_lastBreak _ _ hbreak hw
  obtain ⟨hrep1,hrep2⟩ := NativeMarkers.bounded_repeat isBegin N (l-1) w hbreak hbound
  have hBody := NativeMarkers.bounded_append isBegin N _ _ hrep1 hrep2
    (NativeMarkers.bounded_breaks isBegin N (residue n a m d) endMark (by decide))
  intro i
  unfold block
  let r := a.q-residue n a m d
  change run isBegin ((List.replicate r beginMark ++
      (NativeMarkers.repeatWord (l-1) w ++ List.replicate (residue n a m d) endMark)).drop i) ≤ a.q+N
  by_cases hi : i < r
  · rw [List.drop_append_of_le_length (by simpa using Nat.le_of_lt hi : i ≤ (List.replicate r beginMark).length),
      List.drop_replicate,NativeMarkers.run_frame isBegin beginMark endMark (by decide) (l-1) (r-i) _ w (by omega) hlt]
    have hr : r ≤ a.q := Nat.sub_le _ _
    omega
  · rw [List.drop_append,List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_gt hi :
      (List.replicate r beginMark).length ≤ i),List.nil_append]
    have h := hBody (i - (List.replicate r beginMark).length)
    omega

private theorem cat_bounds {k N : Nat} (f : Fin k → List Letter)
    (he : ∀ i, lastBreak isBegin (f i)) (hb : ∀ i, bounded isBegin N (f i)) :
    lastBreak isBegin (cat f) ∧ bounded isBegin N (cat f) := by
  induction k with
  | zero => simp [cat,lastBreak,bounded,run]
  | succ k ih =>
    have h := ih (fun i => f i.succ) (fun i => he i.succ) (fun i => hb i.succ)
    unfold cat
    rw [List.ofFn_succ,List.flatten_cons]
    exact ⟨NativeMarkers.lastBreak_append _ _ _ (he 0) h.1,
      NativeMarkers.bounded_append _ _ _ _ (he 0) (hb 0) h.2⟩

private theorem cat_first {k : Nat} (hk : 0 < k) (f : Fin k → List Letter)
    (h : run isBegin (f ⟨0,hk⟩) < (f ⟨0,hk⟩).length) :
    run isBegin (cat f) = run isBegin (f ⟨0,hk⟩) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold cat
  rw [List.ofFn_succ,List.flatten_cons]
  exact NativeMarkers.run_append _ _ _ h

private theorem cat_terminal {k : Nat} (hk : 0 < k) (f : Fin k → List Letter)
    (h : terminalBase (f ⟨k-1,by omega⟩)) : terminalBase (cat f) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold cat
  rw [List.ofFn_succ_last,List.flatten_append,List.flatten_singleton]
  exact terminal_append _ _ h
private theorem cat_nonempty {k : Nat} (hk : 0 < k) (f : Fin k → List Letter)
    (h : f ⟨0,hk⟩ ≠ []) : cat f ≠ [] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold cat
  rw [List.ofFn_succ,List.flatten_cons]
  intro hz
  exact h (List.append_eq_nil_iff.mp hz).1

private theorem cat_first_break {k : Nat} (hk : 0 < k) (f : Fin k → List Letter)
    (h : lastBreak isBegin (f ⟨0,hk⟩)) (hn : f ⟨0,hk⟩ ≠ []) :
    run isBegin (cat f) = run isBegin (f ⟨0,hk⟩) :=
  cat_first hk f (NativeMarkers.run_lt_of_lastBreak _ _ h hn)

noncomputable def markerHeight (T : Trees) (e : Tolerances) : Nat → Nat
  | 0 => 0
  | n+1 => (angleAt T e n).q + markerHeight T e n

theorem twisted_markers (T : Trees) (e : Tolerances) (n : Nat) (j : Variable.Row T n) :
    terminalBase (twisted T e n j) ∧
    bounded isBegin (markerHeight T e n) (twisted T e n j) ∧
    run isBegin (twisted T e n j) = markerHeight T e n := by
  induction n with
  | zero =>
    simp only [twisted, markerHeight]
    refine ⟨⟨_,rfl⟩,?_ ,rfl⟩
    intro i
    cases i <;> simp [run,isBegin,beginMark]
  | succ n ih =>
    let a := angleAt T e n
    let c := (actual T e n).c.val
    let l := copies T e n
    let N := markerHeight T e n
    let K := Twist.blocks n a.q
    let f (m : Fin a.q) (d : Fin K) (i : Fin c) :=
      block n a l m.val d.val (twisted T e n (fromSite T e n j (finProdFinEquiv (d,i))))
    let F (m : Fin a.q) (d : Fin K) := cat (f m d)
    let G (m : Fin a.q) := cat (F m)
    change terminalBase (cat G) ∧ bounded isBegin (a.q+N) (cat G) ∧ run isBegin (cat G) = a.q+N
    have hq : 0 < a.q := a.pos
    have hK : 0 < K := by
      unfold K Twist.blocks
      exact Nat.mul_pos (Nat.pow_pos (by decide)) hq
    have hc : 0 < c := (actual T e n).c.property
    have hl : 2 ≤ l := at_least_two T e n
    have hw (i : Fin (actual T e n).k) : twisted T e n (fromSite T e n j i) ≠ [] := by
      intro he
      have hh := size_twisted T e n (fromSite T e n j i)
      rw [he] at hh
      exact a.pos.ne' hh.symm
    have hF (m : Fin a.q) (d : Fin K) :
        lastBreak isBegin (F m d) ∧ bounded isBegin (a.q+N) (F m d) :=
      cat_bounds (f m d)
        (fun i => break_frame n a l m.val d.val _ hl (ih _).1)
        (fun i => frame_bounded n a l m.val d.val N _ hl (hw _) (ih _).1 (ih _).2.1)
    have hG (m : Fin a.q) : lastBreak isBegin (G m) ∧ bounded isBegin (a.q+N) (G m) :=
      cat_bounds (F m) (fun d => (hF m d).1) (fun d => (hF m d).2)
    have hT := cat_bounds G (fun m => (hG m).1) (fun m => (hG m).2)
    refine ⟨?_,hT.2,?_⟩
    · apply cat_terminal hq
      apply cat_terminal hK
      apply cat_terminal hc
      exact terminal_frame n a l (a.q-1) (K-1) _ hl (ih _).1 (last_residue n a)
    · let m : Fin a.q := ⟨0,hq⟩
      let d : Fin K := ⟨0,hK⟩
      let i : Fin c := ⟨0,hc⟩
      have hfl : f m d i ≠ [] := by
        intro he
        have hh := block_length n a hl 0 0 (size_twisted T e n
          (fromSite T e n j (finProdFinEquiv (d,i))))
        change (f m d i).length = l*a.q at hh
        rw [he,List.length_nil] at hh
        exact (Nat.mul_ne_zero (by omega) (Nat.ne_of_gt hq)) hh.symm
      have hFne : F m d ≠ [] := cat_nonempty hc _ hfl
      have hGne : G m ≠ [] := cat_nonempty hK _ hFne
      rw [cat_first_break hq G (hG m).1 hGne]
      change run isBegin (cat (F m)) = _
      rw [cat_first_break hK (F m) (hF m d).1 hFne]
      change run isBegin (cat (f m d)) = _
      rw [cat_first_break hc (f m d) (break_frame n a l 0 0 _ hl (ih _).1) hfl]
      change run isBegin (block n a l 0 0 (twisted T e n _)) = _
      rw [actual_frame_first n a l 0 0 _ hl (hw _) (ih _).1, init_residue,Nat.sub_zero,(ih _).2.2]
end ToralAbC.Nested.DualGauge
