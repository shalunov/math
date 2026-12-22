module
public import CornerAtlas14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14

/-- Affine window centered at t=1/2; its width is allowed to vanish along
    a curved boundary, but it is strictly positive at the point tested. -/
def window (x R t : ℝ) := x + R*(t-1/2)

theorem axis_center {S : Set ℝ} {D : ℕ → ℝ → ℝ} {B x R : ℝ} (k : ℕ) (hR : 0 < R)
    (hs : ∀ t ∈ Ioo (0:ℝ) 2, window x R t ∈ S)
    (h0 : ∀ u ∈ S, |D 0 u| ≤ B)
    (hd : ∀ j < k, ∀ u ∈ S, HasDerivAt (D j) (D (j+1) u) u)
    (hm : ∀ j, 0 < j → j ≤ k → MonotoneOn (D j) S ∨ AntitoneOn (D j) S) :
    |D k x| * R^k ≤ (growth k * 2^k) * B := by
  let E := fun j t => R^j * D j (window x R t)
  have hh : AxisTower k B E := by
    constructor
    · intro t ht
      simpa [E] using h0 _ (hs t ht)
    · intro j hj t ht
      have w : HasDerivAt (window x R) R t := by
        change HasDerivAt (fun v : ℝ => x + R*(v-1/2)) R t
        simpa only [window,mul_one] using ((((hasDerivAt_id' t).sub_const (1/2:ℝ)).const_mul R).const_add x)
      have h := ((hd j hj _ (hs t ht)).comp t w).const_mul (R^j)
      convert h using 1
      · rfl
      simp only [E,pow_succ]
      ring
    intro j hp hj
    have inc {a b : ℝ} (h : a ≤ b) : window x R a ≤ window x R b :=
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hR.le) _
    rcases hm j hp hj with h|h
    · exact .inl fun a ha b hb hab => mul_le_mul_of_nonneg_left
        (h (hs _ ha) (hs _ hb) (inc hab)) (pow_nonneg hR.le _)
    exact .inr fun a ha b hb hab => mul_le_mul_of_nonneg_left
      (h (hs _ ha) (hs _ hb) (inc hab)) (pow_nonneg hR.le _)
  have h := axis_bound hh k le_rfl (x := (1/2:ℝ)) (by constructor <;> norm_num)
  simp only [E,window,sub_self,mul_zero,add_zero,abs_mul,abs_pow,abs_of_pos hR,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)] at h
  simpa only [mul_comm (R^k) |D k x|,mul_right_comm (growth k) B _] using h

/-- Monotone mixed derivatives on a curvilinear domain; each section's
    direction may depend on the other parameter. No rectangle cover is assumed. -/
structure WedgeProfile (r : ℕ) (B : ℝ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop where
  sy : ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) x, |P 0 1 x y| ≤ B
  sx : ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) x, |P 1 0 x y| ≤ B
  dx : ∀ i < r, ∀ j ≤ r, ∀ y, 0 < y → ∀ x ∈ Ioo y 2, HasDerivAt (fun v => P i j v y) (P (i+1) j x y) x
  dy : ∀ j < r, ∀ i ≤ r, ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) x, HasDerivAt (P i j x) (P i (j+1) x y) y
  mx : ∀ i, 0 < i → i ≤ r → ∀ j ≤ r, ∀ y, 0 < y →
    MonotoneOn (fun v => P i j v y) (Ioo y 2) ∨ AntitoneOn (fun v => P i j v y) (Ioo y 2)
  my : ∀ j, 0 < j → j ≤ r → ∀ i ≤ r, ∀ x ∈ Ioo (0:ℝ) 2,
    MonotoneOn (P i j x) (Ioo (0:ℝ) x) ∨ AntitoneOn (P i j x) (Ioo (0:ℝ) x)

variable {r : ℕ} {B : ℝ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}

/-- The doubled *local* windows for the half-wedge, in contrast to trying
    to tile the full wedge with a finite number of rectangles. -/
theorem wedge_geometry {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : 0 < y) (hxy : 2*y ≤ x) :
    (∀ s ∈ Ioo (0:ℝ) 2, window x (x/4) s ∈ Ioo (0:ℝ) 2) ∧
    (∀ s ∈ Ioo (0:ℝ) 2, ∀ t ∈ Ioo (0:ℝ) 2,
      window y (y/4) t ∈ Ioo (0:ℝ) (window x (x/4) s)) := by
  constructor
  · intro s hs
    unfold window
    constructor <;> nlinarith [mul_pos hx.1 hs.1,mul_pos hx.1 (sub_pos.mpr hs.2),hx.2]
  intro s hs t ht
  unfold window
  constructor <;> nlinarith [mul_pos hx.1 hs.1,mul_pos hy ht.1,mul_pos hy (sub_pos.mpr ht.2)]

def kc (k : ℕ) : ℝ := growth k * 2^k

/-- Actual mixed estimates on 0<y≤x/2<1/2: one derivative is saved
    on the collapsing y-fiber even where the facet y=0 meets the diagonal. -/
theorem wedge_vertical (h : WedgeProfile r B P) (i j : ℕ) (hi : i ≤ r) (hj : j+1 ≤ r)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : 0 < y) (hxy : 2*y ≤ x) :
    |P i (j+1) x y| * (x/4)^i * (y/4)^j ≤ kc i * kc j * B := by
  obtain ⟨G,H⟩ := wedge_geometry hx hy hxy
  let S := (window x (x/4)) '' Ioo (0:ℝ) 2
  have Sy : S ⊆ Ioo y 2 := by
    rintro _ ⟨s,hs,rfl⟩
    have z := H s hs (1/2) (by constructor <;> norm_num)
    exact ⟨by simpa [window] using z.2,(G s hs).2⟩
  have F (u : ℝ) (hu : u ∈ S) : |P 0 (j+1) u y| ≤ kc j * B / (y/4)^j := by
    obtain ⟨s,hs,rfl⟩ := hu
    apply (le_div_iff₀ (by positivity)).mpr
    exact axis_center (D := fun k => P 0 (k+1) (window x (x/4) s)) j (by positivity) (H s hs)
      (h.sy _ (G s hs)) (fun k hk v hv => h.dy (k+1) (by omega) 0 (by omega) _ (G s hs) v hv)
      (fun k hk hle => h.my (k+1) (by omega) (by omega) 0 (by omega) _ (G s hs))
  have W := axis_center (D := fun k u => P k (j+1) u y) i (x := x) (R := x/4) (div_pos hx.1 (by norm_num))
      (fun s hs => (show window x (x/4) s ∈ S from mem_image_of_mem _ hs))
      F (fun k hk u hu => h.dx k (by omega) (j+1) hj y hy u (Sy hu))
      (fun k hk hle => (h.mx k hk (by omega) (j+1) hj y hy).imp (fun e => e.mono Sy) (fun e => e.mono Sy))
  have p : 0 < (y/4)^j := by positivity
  apply ((le_div_iff₀ p).mp ?_)
  calc
    _ ≤ _ := W
    _ = _ := by unfold kc; ring

end EAC.ResultI.Count.HP.Geo.Corner14
end
