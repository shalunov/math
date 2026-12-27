import Lean.Elab.Tactic.Omega
namespace ToralAbC.NativeMarkers
def repeatWord {α : Type} (n : Nat) (w : List α) := (List.replicate n w).flatten
def run {α : Type} (p : α → Bool) (w : List α) : Nat := (w.takeWhile p).length

theorem run_append {α : Type} (p : α → Bool) (w v : List α)
    (h : run p w < w.length) : run p (w++v) = run p w := by
  unfold run at *
  rw [List.takeWhile_append,ite_eq_right (by omega)]

theorem run_prefix {α : Type} (p : α → Bool) (a : α) (hp : p a = true)
    (r : Nat) (w : List α) : run p (List.replicate r a ++ w)=r+run p w := by
  unfold run
  simp [hp]

theorem run_frame {α : Type} (p : α → Bool) (a b : α) (hp : p a = true)
    (l r t : Nat) (w : List α) (hl : 1 ≤ l) (h : run p w < w.length) :
    run p (List.replicate r a ++ (repeatWord l w ++ List.replicate t b)) = r + run p w := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have he : repeatWord (l+1) w = w ++ repeatWord l w := rfl
  rw [run_prefix p a hp,he,List.append_assoc,run_append _ _ _ h]

theorem reverse_repeatWord {α : Type} (n : Nat) (w : List α) :
    (repeatWord n w).reverse = repeatWord n w.reverse := by
  simp [repeatWord,List.reverse_flatten]

theorem run_frame_tail {α : Type} (p : α → Bool) (a b : α) (hp : p b = true)
    (l r t : Nat) (w : List α) (hl : 1 ≤ l) (h : run p w.reverse < w.reverse.length) :
    run p (List.replicate r a ++ (repeatWord l w ++ List.replicate t b)).reverse =
      t + run p w.reverse := by
  simp only [List.reverse_append,List.reverse_replicate,reverse_repeatWord,List.append_assoc]
  exact run_frame p b a hp l t r w.reverse hl h
def lastBreak {α : Type} (p : α → Bool) (w : List α) : Prop :=
  ∀ a, w.getLast? = some a → p a = false

theorem run_lt_of_lastBreak {α : Type} (p : α → Bool) (w : List α)
    (h : lastBreak p w) (hn : w ≠ []) : run p w < w.length := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil =>
      have he := h a (by simp)
      simp [run, he]
    | cons b w =>
      have hh : lastBreak p (b::w) := by
        intro u hu
        apply h u
        simpa using hu
      have hh' := ih hh (by simp)
      cases he : p a
      · simp [run,he]
      · simp only [run, List.takeWhile_cons,he, ↓reduceIte,List.length_cons] at *
        omega

def bounded {α : Type} (p : α → Bool) (N : Nat) (w : List α) : Prop :=
  ∀ i, run p (w.drop i) ≤ N

theorem bounded_append {α : Type} (p : α → Bool) (N : Nat) (w v : List α)
    (hb : lastBreak p w) (hw : bounded p N w) (hv : bounded p N v) :
    bounded p N (w++v) := by
  intro i
  by_cases hi : i < w.length
  · have hz : lastBreak p (w.drop i) := by
      intro a ha
      rw [List.getLast?_drop, ite_eq_right (Nat.not_le_of_lt hi)] at ha
      exact hb a ha
    have hn : w.drop i ≠ [] := fun hn => (Nat.not_le_of_lt hi) (List.drop_eq_nil_iff.mp hn)
    rw [List.drop_append_of_le_length (Nat.le_of_lt hi),run_append _ _ _ (run_lt_of_lastBreak _ _ hz hn)]
    exact hw i
  · rw [List.drop_append,List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hi),List.nil_append]
    exact hv _

theorem lastBreak_append {α : Type} (p : α → Bool) (w v : List α)
    (hw : lastBreak p w) (hv : lastBreak p v) : lastBreak p (w++v) := by
  intro a ha
  cases he : v.getLast? with
  | none =>
    exact hw a (by simpa [List.getLast?_append,he] using ha)
  | some b =>
    rw [List.getLast?_append,he] at ha
    simp at ha
    subst b
    exact hv a he

theorem bounded_repeat {α : Type} (p : α → Bool) (N l : Nat) (w : List α)
    (hb : lastBreak p w) (hw : bounded p N w) :
    lastBreak p (repeatWord l w) ∧ bounded p N (repeatWord l w) := by
  induction l with
  | zero => simp [repeatWord,lastBreak,bounded,run]
  | succ l ih =>
    change lastBreak p (w++repeatWord l w) ∧ bounded p N (w++repeatWord l w)
    exact ⟨lastBreak_append p w _ hb ih.1,bounded_append p N w _ hb hw ih.2⟩
theorem bounded_breaks {α : Type} (p : α → Bool) (N t : Nat)
    (b : α) (hb : p b = false) : bounded p N (List.replicate t b) := by
  intro i
  simp [run,List.drop_replicate,hb]

theorem frame_anchor {α : Type} (p : α → Bool) (a b : α) (ha : p a = true)
    (hb : p b = false) (q N l r t i : Nat) (hq : 0 < q) (hr : r ≤ q)
    (w : List α) (hl : 1 ≤ l) (hstop : lastBreak p w) (hw : w ≠ [])
    (hbounded : bounded p N w) :
    (run p ((List.replicate r a ++ (repeatWord l w ++ List.replicate t b)).drop i) = q+N) ↔
      (i = 0 ∧ r = q ∧ run p w = N) := by
  have h0 : run p w ≤ N := hbounded 0
  have hlt := run_lt_of_lastBreak _ _ hstop hw
  obtain ⟨hrep1,hrep2⟩ := bounded_repeat p N l w hstop hbounded
  have hBody := bounded_append p N _ _ hrep1 hrep2 (bounded_breaks p N t b hb)
  by_cases hi : i < r
  · rw [List.drop_append_of_le_length (by simpa using Nat.le_of_lt hi : i ≤ (List.replicate r a).length),
      List.drop_replicate,run_frame p a b ha l (r-i) t w hl hlt]
    constructor
    · intro he
      exact ⟨by omega,by omega,by omega⟩
    · rintro ⟨rfl,rfl,e⟩
      omega
  · rw [List.drop_append,List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_gt hi :
      (List.replicate r a).length ≤ i),List.nil_append]
    have hbad := hBody (i - (List.replicate r a).length)
    constructor
    · intro he
      omega
    · rintro ⟨rfl,rfl,_⟩
      omega
end ToralAbC.NativeMarkers
