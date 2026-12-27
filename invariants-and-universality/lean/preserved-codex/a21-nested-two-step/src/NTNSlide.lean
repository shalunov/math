import NTNBand

/-! Exclude a slide even when the center and margins have different time
scales. Only a half-cell comparison is necessary to locate the left margin. -/
noncomputable section
open Function
namespace ToralAbC.Nested
open Symbolic Feldman

def Readable {A B : Type} {k : ℕ} (W : A → Fin k → B) :=
  ∀ a b u m, 0 < u → u+m ≤ k → k/2 ≤ m →
    ¬ ∀ i : ℕ, i < m → ∀ hi hj, W a ⟨u+i,hi⟩ = W b ⟨i,hj⟩

namespace Slide
variable {s N t t' : ℕ} {f g : ℕ → ℕ}

def At (s t : ℕ) (r : Fin N) (f : ℕ → ℕ) (A : ℕ) :=
  ∀ i < span s N t, f (A+i) = letter s (run s t r.val) i

theorem locate (hs : 8 ≤ s) (ht : 0 < t) {r q : Fin N} {u A : ℕ}
    (hf : At s t' q f A) (hg : At s t r g 0)
    (ht' : t ≤ t') (hreg : q.val ≤ r.val → t' = t)
    (hx : A ≤ u+span s N t/2) (hy : u+span s N t/2 < A+span s N t')
    (he : ∀ i < span s N t, f (u+i) = g i) : q = r := by
  let C := span s N t
  let H := span s N t'
  have hC : C ≤ H := Nat.mul_le_mul_left _ ht'
  have hr := runs_pos (by omega : 0 < s) ht r.val
  have hb : 16*run s t r.val ≤ C :=
    le_trans (Nat.mul_le_mul_right _ (le_trans (by decide : 16 ≤ (8:ℕ)^3)
      (Nat.pow_le_pow_left hs _))) (many_runs (by omega) r)
  change A ≤ u+C/2 at hx
  change u+C/2 < A+H at hy
  obtain ⟨x,y,h₁,h₂,h₃⟩ : ∃ x y, A+x=u+y ∧ x+C/2 ≤ H ∧ y+C/2 ≤ C := by
    by_cases h : A ≤ u
    · exact ⟨u-A,0,by omega,by omega,by omega⟩
    · exact ⟨0,A-u,by omega,by omega,by omega⟩
  have eq (i : ℕ) (hi : i ≤ C/2-1) :
      letter s (run s t' q.val) (x+i) = letter s (run s t r.val) (y+i) := by
    have hh : y+i < C := by omega
    rw [← hf _ (by change _ < H;omega),← hg _ hh,zero_add,← add_assoc,h₁,add_assoc,he _ hh]
  apply Fin.ext
  rcases lt_trichotomy q.val r.val with h|h|h
  · have hg' : s*s*run s t q.val ≤ run s t r.val := runs_grow (by omega) h
    have hsmall : run s t q.val ≤ run s t r.val :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hg'
    rw [hreg h.le] at eq
    exact (disjoint_runs hs (runs_pos (by omega) ht _) hg' x y _ (by omega : 4*run s t q.val ≤ C/2-1) eq).elim
  · exact h
  · have hg' : s*s*run s t r.val ≤ run s t' q.val :=
      le_trans (runs_grow (by omega) h) (Nat.mul_le_mul_right _ ht')
    exact (disjoint_runs hs hr hg' y x _ (by omega : 4*run s t r.val ≤ C/2-1)
      (fun i hi => (eq i hi).symm)).elim

theorem cross (hs : 8 ≤ s) (ht : 0 < t) {r q : Fin N} {u : ℕ}
    (hg : At s t r g 0) (hf : At s t q f (span s N t))
    (hq : r.val < q.val) (hu : 0 < u) (hx : u < span s N t)
    (he : ∀ i < span s N t, f (u+i) = g i) : False := by
  let C := span s N t
  change u < C at hx
  have hh : s*s*run s t r.val ≤ run s t q.val := runs_grow (by omega) hq
  have eq (i : ℕ) (hi : i ≤ u-1) :
      letter s (run s t r.val) (C-u+i) = letter s (run s t q.val) (0+i) := by
    have hb : C-u+i < C := by omega
    rw [zero_add,← hg _ hb,zero_add,← he _ hb,show u+(C-u+i) = C+i by omega]
    exact hf i (by change i < C;omega)
  by_cases hl : 4*run s t r.val ≤ u-1
  · exact disjoint_runs hs (runs_pos (by omega) ht _) hh _ _ _ hl eq
  have hq' : 4*run s t r.val ≤ run s t q.val :=
    le_trans (Nat.mul_le_mul_right _ (by nlinarith : 4 ≤ s*s)) hh
  have h := eq (u-1) le_rfl
  rw [show C-u+(u-1) = span s N t-1 by change _ = C-1;omega,
      last_digit hs ht r,zero_add,letter,Nat.div_eq_of_lt (by omega),Nat.zero_mod] at h
  omega

end Slide
end ToralAbC.Nested
