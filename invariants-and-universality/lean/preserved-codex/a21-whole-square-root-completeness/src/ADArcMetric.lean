import ADArc

/-! A single forecast close to two independent cyclic readings makes
some unrotated crops close in the actual matching metric. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {A : Type} [DecidableEq A] {q p r s l u v : ℕ} {w z : List A}
  {f : ℕ → A} {δ : ℝ}

theorem count_changes (hw : w.length = q) (hu : u+l ≤ q) (hs : s+l ≤ q)
    (ha : ∀ i < l, phase q p (s+i) = u+i ∧ phase q r (s+i) = v+i) :
    (Variable.changed (crop w u l) (crop z v l)).card ≤
      (defects q p w f).card + (defects q r z f).card := by
  refine le_trans ?_ (Finset.card_union_le (defects q p w f) (defects q r z f))
  apply Finset.card_le_card_of_injOn (fun i => s+i.val)
  · intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hl := i.isLt.trans_eq (crop_exact (hw.symm ▸ hu : u+l ≤ w.length))
    rw [crop_at hl,crop_at hl] at he
    have hr : s+i.val ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    apply Finset.mem_union.mpr
    by_cases h : w[u+i.val]? = some (f (s+i.val))
    · right
      refine Finset.mem_filter.mpr ⟨hr,?_⟩
      rw [(ha _ hl).2]
      exact fun h' => he (h'.trans h.symm)
    left
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    rwa [(ha _ hl).1]
  · intro i _ j _ hij
    exact Fin.ext (Nat.add_left_cancel hij)

theorem close_arc (hw : w.length = q) (hz : z.length = q)
    (hd : 0 ≤ δ) (hf : fits q δ w f) (hg : fits q δ z f) :
    ∃ l u v, q ≤ 3*l ∧ u+l ≤ q ∧ v+l ≤ q ∧
      fbar (crop w u l) (crop z v l) ≤ 6*δ := by
  obtain ⟨p,hp,ht⟩ := hf
  obtain ⟨r,hr,hj⟩ := hg
  obtain ⟨s,l,u,v,hq,hs,hu,hv,ha⟩ := common_arc hp hr
  have hw' := crop_exact (hw.symm ▸ hu : u+l ≤ w.length)
  have hz' := crop_exact (hz.symm ▸ hv : v+l ≤ z.length)
  refine ⟨l,u,v,hq,hu,hv,(fbar_upper (hz'.trans hw'.symm) (by omega)).trans ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < (crop w u l).length by omega))]
  conv_rhs => rhs; rw [hw']
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (count_changes (f:=f) (z:=z) hw hu hs ha)
  rw [Nat.cast_add] at hh
  have he : (q:ℝ) ≤ 3*l := by exact_mod_cast hq
  linarith only [hh,ht,hj,mul_le_mul_of_nonneg_right he hd]

end ToralAbC.Nested.Descent.Shift
