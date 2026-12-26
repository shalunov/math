import IU1077DihedralLink
set_option autoImplicit false
namespace IU1077.Cap.Development
noncomputable section

def vertical (p : H) := p.u = 0 ∧ p.v = 0
def ray (p : H) := vertical p ∨ p.c = 0
def horizontal (p : H) := (p.u ≠ 0 ∨ p.v ≠ 0) ∧ p.c = 0
def area (p q : H) := p.u*q.v-p.v*q.u

theorem dir_ray (i : Slot) : ray (dir i) := by
  have h : ∀ j : Slot, ray (dir j) := by
    unfold ray vertical
    decide +kernel
  exact h i

theorem separate (i j : Slot) (h : i ≠ j) :
    (horizontal (dir i) ∧ horizontal (dir j) ∧ area (dir i) (dir j) ≠ 0) ∨
    (dir i = Zh ∧ horizontal (dir j)) ∨
    (horizontal (dir i) ∧ dir j = Zh) := by
  have hs : ∀ u v : Slot, u ≠ v →
      (horizontal (dir u) ∧ horizontal (dir v) ∧ area (dir u) (dir v) ≠ 0) ∨
      (dir u = Zh ∧ horizontal (dir v)) ∨
      (horizontal (dir u) ∧ dir v = Zh) := by
    unfold horizontal
    decide +kernel
  exact hs i j h

theorem inv_ray {p : H} (h : ray p) : ray p⁻¹ := by
  simpa [ray,vertical,inv_coords] using h

theorem one_ray : ray 1 := Or.inr rfl

theorem b_ray {i g} (h : g ∈ B i) (hn : g ≠ 1) : ray (η g) := by
  obtain ⟨s,_,he⟩ := b_nonzero h hn
  rw [he]
  rcases dir_ray i with ⟨hu,hv⟩|hc
  · left
    simp [vertical,scale,hu,hv]
  right
  simp [scale,hc]

theorem skew {p q : H} (hp : horizontal p) (hq : horizontal q)
    (ha : area p q ≠ 0) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    ¬ray (scale p s*scale q t) := by
  have hc : (scale p s*scale q t).c = s*t*area p q := by
    simp only [mul_coords,scale,hp.2,hq.2,area]
    ring
  have hn := mul_ne_zero (mul_ne_zero hs ht) ha
  rintro (⟨hu,hv⟩|hz)
  · simp only [mul_coords,scale] at hu hv
    apply hn
    unfold area
    calc
      _ = (s*p.u+t*q.u)*(t*q.v)-(s*p.v+t*q.v)*(t*q.u) := by ring
      _ = _ := by rw [hu,hv,zero_mul,zero_mul,sub_zero]
  exact hn (hc.symm.trans hz)

theorem skew_central {q : H} (hq : horizontal q)
    {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    ¬ray (scale Zh s*scale q t) ∧ ¬ray (scale q t*scale Zh s) := by
  have hx : ¬(q.u = 0 ∧ q.v = 0) := by
    rintro ⟨hu,hv⟩
    exact hq.1.elim (· hu) (· hv)
  simp [ray,vertical,mul_coords,scale,Zh,hq.2,ht,hs,show (2:F) ≠ 0 by decide +kernel,hx]

theorem two_skew {i j g h} (hg : g ∈ B i) (hn : g ≠ 1)
    (hh : h ∈ B j) (hm : h ≠ 1) (hij : i ≠ j) : ¬ray (η (g*h)) := by
  obtain ⟨s,hs,he⟩ := b_nonzero hg hn
  obtain ⟨t,ht,hf⟩ := b_nonzero hh hm
  rw [map_mul,he,hf]
  rcases separate i j hij with ⟨hi,hj,ha⟩|⟨hi,hj⟩|⟨hi,hj⟩
  · exact skew hi hj ha hs ht
  · rw [hi]
    exact (skew_central hj hs ht).1
  rw [hj]
  exact (skew_central hi ht hs).2

theorem b_bound : LinkBound B 4 := by
  intro i n g hs hn he
  cases hs with
  | single _ h => exact h he
  | cons hg ha hij ht =>
    cases ht with
    | single hh hb => exact two_skew hg ha hh hb hij (by rw [he,map_one]; exact one_ray)
    | cons hh hb _ ht =>
      cases ht with
      | single hk hc =>
        rw [← mul_assoc] at he
        apply two_skew hg ha hh hb hij
        rw [eq_inv_of_mul_eq_one_left he,map_inv]
        exact inv_ray (b_ray hk hc)
      | cons _ _ _ ht => have := segment_pos ht; omega

/-- Each step uses two edges. Multipliers 6, 4, 2 correspond to angles
π/6, π/4 and π/2 at a, b and c respectively. -/
theorem link_bounds : LinkBound A 6 ∧ LinkBound B 4 ∧ ∀ i, LinkBound (C i) 2 :=
  ⟨a_bound,b_bound,c_bound⟩

end
end IU1077.Cap.Development
