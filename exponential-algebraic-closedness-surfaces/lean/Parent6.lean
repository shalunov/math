module
public import Fibers6
@[expose] public section
noncomputable section
open Set Submodule
namespace EAC.ResultI.Count
variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V E : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {P : Pattern (ExpIndex n)} {r : ExpIndex n} {m : ℕ}

namespace Display
variable (D : Display (q := q) F)

def live (E : Set (Point n)) (P : Pattern (ExpIndex n)) :=
  Groups F.support P ∧ ∃ x, graph x ∈ E ∧ D.fits P x

def bad (i : ExpIndex n) (_t : ℝ) (x : Vec n) := ∃ e, At q x e ∧ e (D.a i) = 0

theorem exceptions (hq : Generic V q) (hc : AddDim V 1) :
    Small 9 (fun t x => ∃ i ∈ F.support, D.bad i t x) := by
  classical
  apply Small.union F.support D.bad
  intro i hi
  let a : ↥F.support → Aff q := fun j => D.a j.val
  obtain ⟨C,h⟩ := affine_zeros hq hc a
  have hm : D.a i ∈ span ℂ (range a) := subset_span (show D.a i ∈ range a from ⟨⟨i,hi⟩,rfl⟩)
  exact ⟨C+1,by simp,fun _ ht s hs => const_bound (h _ hm (D.nonzero hi) s hs) ht 9⟩

theorem windows (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (sub : E ⊆ V)
    (hp : Prime F) (hz : fiberEval q F = 0) (hchar : noCharacter (q := q) F)
    (few : ∀ P, D.live E P → D.Few E P m)
    (grid : ∀ P, D.live E P → ∀ i j k l, pair P i j → pair P k l →
        Minor (row i j) (row k l) → Lattice V (row i j) (row k l)) :
    Small 9 fun t x => 2 ≤ t^12 ∧ supportBox (q := q) F r m (t^12) x ∧ graph x ∈ E := by
  classical
  let I := F.support.powerset.powerset.filter (D.live E)
  have hh : Small 9 (fun t x => ∃ P ∈ I, D.window E P r m t x) := by
    apply Small.union I (fun P => D.window E P r m)
    intro P hP
    have hl := (Finset.mem_filter.mp hP).2
    exact D.pattern_count hq hc hf sub hp hchar hl.1 (few P hl) (grid P hl)
  apply ((D.exceptions hq hc).or hh).mono
  rintro t x ⟨ht,hb,he⟩
  obtain ⟨e,hx,hv⟩ := D.vanish hq hz (sub he)
  by_cases ha : ∀ i ∈ F.support, e (D.a i) ≠ 0
  · obtain ⟨P,hP,hmin⟩ := partition F.support _ hv
    have hmem : P ∈ F.support.powerset.powerset := Finset.mem_powerset.mpr fun u hu =>
      Finset.mem_powerset.mpr (hP.1 u hu).2
    have hfit : D.fits P x := ⟨e,hx,ha,hmin⟩
    exact Or.inr ⟨P,Finset.mem_filter.mpr ⟨hmem,hP,x,he,hfit⟩,ht,hb,he,hfit⟩
  push Not at ha
  obtain ⟨i,hi,h0⟩ := ha
  exact Or.inl ⟨i,hi,e,hx,h0⟩

theorem bound (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (sub : E ⊆ V)
    (hp : Prime F) (hz : fiberEval q F = 0) (hchar : noCharacter (q := q) F)
    (few : ∀ P, D.live E P → D.Few E P m)
    (grid : ∀ P, D.live E P → ∀ i j k l, pair P i j → pair P k l →
        Minor (row i j) (row k l) → Lattice V (row i j) (row k l)) :
    quarterBound (q := q) E F r m := by
  obtain ⟨C,hC,h⟩ := D.windows (r := r) hq hc hf sub hp hz hchar few grid
  refine ⟨C^4,pow_pos (by linarith) _,fun B hB s hs => ?_⟩
  let t := B ^ ((↑(12:ℕ) : ℝ)⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) (by positivity)
  have he : t^12 = B := Real.rpow_inv_natCast_pow (by linarith) (by decide)
  have hh := h t ht s (by intro x hx; rw [he]; exact ⟨hB,hs x hx⟩)
  calc
    _ ≤ (C*t^9)^4 := pow_le_pow_left₀ (by positivity) hh _
    _ = C^4 * B^3 := by rw [mul_pow,← he,← pow_mul,← pow_mul]

/-- Failure on the specified locus produces a live pattern on that same locus.
The competing estimates are stated on integer periods and integer pairs. -/
theorem obstruction (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (sub : E ⊆ V)
    (hp : Prime F) (hz : fiberEval q F = 0) (hchar : noCharacter (q := q) F)
    (h : ¬ quarterBound (q := q) E F r m) :
    ∃ P, D.live E P ∧ (¬D.Few E P m ∨
      ∃ i j k l, pair P i j ∧ pair P k l ∧ Minor (row i j) (row k l) ∧
        ¬ Lattice V (row i j) (row k l)) := by
  by_contra! hh
  apply h (D.bound hq hc hf sub hp hz hchar (fun P hl => (hh P hl).1) _)
  exact fun P hl => (hh P hl).2

end Display
end EAC.ResultI.Count
end
