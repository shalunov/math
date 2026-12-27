import IU13BTables

/-! A finite check for exactly the canonical rows, including minimality
of the width and all the finite output bounds. -/
noncomputable section
namespace IU13B.Numeric
open IU13B.Tables
open scoped Classical

theorem same_pack (d : ℕ) (x y : C) :
    Same d x y ↔ (pack d x).val = (pack d y).val := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases k : i < d
    · exact (pack_read x d i k).trans ((h i k).trans (pack_read y d i k).symm)
    · have p : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt k)
      rw [Nat.testBit_lt_two_pow ((pack d x).isLt.trans_le p),
        Nat.testBit_lt_two_pow ((pack d y).isLt.trans_le p)]
  · intro h i k
    rw [← pack_read x d i k,← pack_read y d i k,Fin.ext h]

theorem mod_pack (d i : ℕ) : (pack d (sample i)).val = i % 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases h : j < d
  · rw [decide_eq_true h,Bool.true_and]
    exact pack_read _ _ _ h
  · rw [decide_eq_false h,Bool.false_and]
    exact Nat.testBit_lt_two_pow ((pack d _).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))

def valAt (r : Row) (i : ℕ) := r.2[i]?.getD 0

def Canon (n : ℕ) (r : Row) :=
  r.2.length = 2 ^ r.1 ∧ (∀ i < 2 ^ r.1, valAt r i < 2 ^ n) ∧
  ∀ k < r.1, ∃ i < 2 ^ r.1, ∃ j < 2 ^ r.1,
    i % 2 ^ k = j % 2 ^ k ∧ valAt r i ≠ valAt r j

theorem sample_lookup (r : Row) {i : ℕ} (h : i < 2 ^ r.1) :
    lookup r (sample i) = valAt r i := by
  rw [lookup,mod_pack,Nat.mod_eq_of_lt h]
  rfl

theorem minimal {n : ℕ} (t : Term n) {k : ℕ} (hk : k < depth t) :
    ∃ i < 2 ^ depth t, ∃ j < 2 ^ depth t, i % 2 ^ k = j % 2 ^ k ∧
      valAt (row t) i ≠ valAt (row t) j := by
  have h := ((least t _).mp rfl).2 k hk
  unfold OnSamples at h
  push Not at h
  obtain ⟨x,y,hxy,ne⟩ := h
  let i := pack (depth t) (sample x)
  let j := pack (depth t) (sample y)
  refine ⟨i.val,i.isLt,j.val,j.isLt,?_,?_⟩
  · rw [← mod_pack,← mod_pack,← same_pack]
    intro a ha
    have h := ha.trans hk
    exact (trunc _ _ a h).trans ((hxy a ha).trans (trunc _ _ a h).symm)
  · change lookup (row t) (sample x) ≠ lookup (row t) (sample y)
    rw [correct,correct]
    exact fun e => ne (Fin.ext e)

theorem row_ok {n : ℕ} (t : Term n) : Canon n (row t) := by
  refine ⟨by simp [row],fun i hi => ?_,fun _ h => minimal t h⟩
  rw [← sample_lookup _ hi,correct]
  exact (t _).isLt

def term {n : ℕ} {r : Row} (h : Canon n r) : Term n where
  toFun x := ⟨lookup r x,h.2.1 _ (pack _ x).isLt⟩
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.congr_of_eventuallyEq (f := fun _ : C =>
      (⟨lookup r x,h.2.1 _ (pack _ x).isLt⟩ : Fin (2 ^ n))) continuousAt_const
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x r.1).mem_nhds
      (PiNat.self_mem_cylinder x _)] with y hy
    apply Fin.ext
    change lookup r y = lookup r x
    rw [lookup,lookup,(same_pack _ _ _).mp (PiNat.mem_cylinder_iff.mp hy)]

theorem depth_term {n : ℕ} {r : Row} (h : Canon n r) : depth (term h) = r.1 := by
  apply (least _ _).mpr
  constructor
  · intro i j k
    apply Fin.ext
    change lookup r _ = lookup r _
    rw [lookup,lookup,(same_pack _ _ _).mp k]
  · intro k hk p
    obtain ⟨i,hi,j,hj,m,d⟩ := h.2.2 _ hk
    have e : Same k (sample i) (sample j) := by rw [same_pack,mod_pack,mod_pack,m]
    have c : lookup r (sample i) = lookup r (sample j) := congrArg Fin.val (p i j e)
    rw [sample_lookup _ hi,sample_lookup _ hj] at c
    exact d c

theorem restore {n : ℕ} {r : Row} (h : Canon n r) : row (term h) = r := by
  unfold row
  rw [depth_term h]
  refine Prod.ext rfl ?_
  apply List.ext_getElem
  · simp [h.1]
  · intro i hi hj
    have b : i < 2 ^ r.1 := h.1 ▸ hj
    simpa [valAt,hj,b,term] using sample_lookup r b

def wordRow (l : List Row) (i : ℕ) := l[i]?.getD (0,[])
def WordOK (l : List Row) := ∀ i < l.length, Canon i (wordRow l i)

theorem word_row (s : Stem) (i : ℕ) (h : i < s.len) :
    wordRow (rows s) i = row (s.pad i) := by
  simp [wordRow,rows,h,s.pad_eq i h]

theorem word_ok (s : Stem) : WordOK (rows s) := by
  intro i hi
  have e : i < s.len := by simpa [rows] using hi
  rw [word_row s i e]
  exact row_ok _

def stem {l : List Row} (h : WordOK l) : Stem :=
  ⟨l.length,fun i hi => term (h i hi)⟩

theorem stem_rows {l : List Row} (h : WordOK l) : rows (stem h) = l := by
  apply List.ext_getElem
  · simp [rows,stem]
  · intro i _ hi
    simpa [rows,stem,hi,wordRow] using restore (h i hi)

end IU13B.Numeric
