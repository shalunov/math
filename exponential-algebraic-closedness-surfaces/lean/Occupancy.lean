module
public import GridCurve
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.Grid

def interval (R : ℤ) := Finset.Icc (-R) R
def tile (L : ℤ) (z : Z2) : Z2 := (z.1 / L,z.2 / L)

theorem block {L : ℤ} (hL : 0 < L) (z : ℤ) : z ∈ seg L (z/L) :=
  ⟨Int.ediv_mul_le _ hL.ne',(Int.lt_ediv_add_one_mul_self _ hL).le⟩

theorem nearby {L : ℤ} (hL : 0 < L) {i j : ℤ} (h : i/L = j/L) : j-i ∈ interval L := by
  obtain ⟨a,b⟩ := block hL i
  obtain ⟨c,d⟩ := block hL j
  rw [h] at a b
  rw [add_mul,one_mul] at b d
  exact Finset.mem_Icc.mpr (by omega)

theorem pack {L N : ℤ} (hL : 0 < L) (S : Finset Z2) (A : ℕ)
    (h : ∀ d : Z2, d ≠ 0 → ∀ U : Finset Z2, (∀ z ∈ U, z ∈ S ∧ z+d ∈ S) → U.card ≤ A)
    {f : ℤ → ℤ → ℝ} {D : ℕ} (ha : Axis D D f) {x y : ℤ} (hn : f x y ≠ 0)
    (hb : ∀ z ∈ S, z.1 / L ∈ interval N ∧ z.2 / L ∈ interval N ∧ f z.1 z.2 = 0) :
    S.card ≤ budget D D * (interval N).card + A * ((interval L).card * (interval L).card) := by
  classical
  let P := fun z => ∀ w ∈ S, tile L z = tile L w → z = w
  apply split (P := P) (Q := fun z => ¬P z) (fun z _ => em _)
  · intro U hu hU
    have hi : InjOn (tile L) (↑U) := fun z hz w hw => hU z hz w (hu hw)
    rw [← Finset.card_image_iff.mpr hi]
    apply cells hL ha hn
    · intro t ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨(hb z (hu hz)).1,(hb z (hu hz)).2.1⟩
    · intro t ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
      have he := (hb z (hu hz)).2.2
      rintro (hp|hp)
      · exact he.symm.not_lt (hp z.1 (block hL _) z.2 (block hL _))
      · exact he.not_lt (hp z.1 (block hL _) z.2 (block hL _))
  intro U hu hU
  unfold P at hU
  push Not at hU
  choose! w hw he hne using hU
  rw [← Finset.card_product]
  let g : Z2 → Z2 := fun z => w z - z
  have hm : ∀ z ∈ U, g z ∈ interval L ×ˢ interval L := by
    intro z hz
    exact Finset.mem_product.mpr ⟨nearby hL (congrArg Prod.fst (he z hz)),
      nearby hL (congrArg Prod.snd (he z hz))⟩
  apply fibers hm
  intro d T ht hT
  by_cases hd : d = 0
  · have hem : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      hne z (ht hz) (sub_eq_zero.mp ((hT z hz).trans hd)).symm
    simp [hem]
  apply h d hd T
  intro z hz
  exact ⟨hu (ht hz),by rw [← hT z hz,show z+g z = w z by unfold g; abel]; exact hw z (ht hz)⟩

def scale : ℝ := (2 + Real.pi) / (2 * Real.pi)

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem index_bound {t : ℝ} (ht : 1 ≤ t) {i : ℤ} (hi : |(i:ℝ)| ≤ height (2*t^12)) :
    i / ⌈t^4⌉ ∈ interval ⌈scale * t^8⌉ := by
  have ht' : 0 < t := by linarith
  have hL : 0 < ⌈t^4⌉ := Int.ceil_pos.mpr (by positivity)
  have hk := scale_pos
  have h : height (2*t^12) ≤ (↑⌈scale * t^8⌉ : ℝ) * ↑⌈t^4⌉ := by
    calc
      height (2*t^12) ≤ scale * t^8 * t^4 := by
        unfold height scale
        rw [mul_assoc,← pow_add,div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 12)) Real.pi_pos.le]
      _ ≤ _ := mul_le_mul (Int.le_ceil _) (Int.le_ceil _) (by positivity)
          (Int.cast_nonneg (Int.ceil_nonneg (by positivity)))
  have h' : |i| ≤ ⌈scale * t^8⌉ * ⌈t^4⌉ := by exact_mod_cast hi.trans h
  obtain ⟨hl,hu⟩ := abs_le.mp h'
  exact Finset.mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le hL).mpr (by rw [neg_mul]; exact hl),
    Int.ediv_le_of_le_mul hL hu⟩

theorem size {R t : ℝ} (hR : 0 ≤ R) (ht : 1 ≤ t) :
    ((interval ⌈R*t⌉).card:ℝ) ≤ (2*R+3)*t := by
  have h : 0 ≤ ⌈R*t⌉ := Int.ceil_nonneg (mul_nonneg hR (by linarith))
  have he : ((interval ⌈R*t⌉).card : ℤ) = ⌈R*t⌉+1-(-⌈R*t⌉) := by
    rw [interval,Int.card_Icc,Int.toNat_of_nonneg (by omega)]
  rw [← Int.cast_natCast,he]
  push_cast
  linarith [Int.ceil_lt_add_one (R*t)]

end EAC.ResultI.Count.Grid
end
