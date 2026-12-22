module
public import HornCoherent14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14.Horn
variable {r d : ℕ} {B : ℝ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}
def price (B : ℝ) : ℕ → ℕ → ℝ
  | 0,0 => 1
  | i+1,0 => kc i * B * 4^i
  | i,j+1 => kc i * kc j * B * (4^i*4^j)

theorem scale_pow (x : ℝ) (j : ℕ) : (x/4)^j * 4^j = x^j := by rw [←mul_pow];congr 1;ring

theorem horn_domain {d : ℕ} (hd : 0 < d) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    u^d ∈ Ioo (0:ℝ) 1 ∧ 0 < horn d u v ∧ 2*horn d u v ≤ u^d := by
  have hx : 0 < u^d := pow_pos hu.1 _
  have h := mul_le_of_le_one_right hx.le (pow_le_one₀ hv.1.le hv.2.le (n := d))
  exact ⟨⟨hx,pow_lt_one₀ hu.1.le hu.2 hd.ne'⟩, div_pos (mul_pos hx (pow_pos hv.1 _)) (by norm_num),
    by unfold horn;linarith⟩

theorem coeff_budget (h : WedgeProfile (2*r) B P) (hB : 0 ≤ B) (hd : 0 < d)
    (h0 : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, 0 < y → 2*y ≤ x → |P 0 0 x y| ≤ 1)
    {k l : ℕ} (hk : k ≤ r) (hl : l ≤ r) (hkd : k ≤ d) (hld : l ≤ d)
    {s : ℕ × ℕ × ℝ} (hs : s ∈ allTerms d k l)
    {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    |s.2.2 * basis P (u^d) (horn d u v) s.1 s.2.1| ≤
      (u^k*v^l) * (|s.2.2| * price B s.1 s.2.1) := by
  by_cases hz : s.2.2 = 0
  · simp [hz]
  have ⟨h1,h2,h3,h4⟩ := support hs
  let x := u^d
  let y := horn d u v
  have ⟨hx,hy,hxy⟩ := horn_domain hd hu hv
  have px : 0 < x := hx.1
  have py : 0 < y := hy
  have X : x ≤ u^k := pow_le_pow_of_le_one hu.1.le hu.2.le hkd
  have Y : y ≤ u^k*v^l := by
    have H := mul_le_mul X (pow_le_pow_of_le_one hv.1.le hv.2.le hld)
      (pow_nonneg hv.1.le _) (pow_nonneg hu.1.le _)
    unfold y horn
    linarith [mul_nonneg (pow_nonneg hu.1.le d) (pow_nonneg hv.1.le d)]
  have H : |basis P x y s.1 s.2.1| ≤ (u^k*v^l)*price B s.1 s.2.1 := by
    cases hj : s.2.1 with
    | zero =>
      have el : l = 0 := by rcases h3 with a|a|a; exact (hz a).elim; exact a; omega
      cases hi : s.1 with
      | zero =>
        have ek : k = 0 := by rcases h4 with a|a|a; exact (hz a).elim; omega; omega
        simpa only [basis,price,ek,el,pow_zero,one_mul] using h0 x hx y hy hxy
      | succ i =>
        have W := wedge_horizontal h i (by omega) hx hy hxy
        have W' := mul_le_mul_of_nonneg_right W (by positivity : 0 ≤ (4:ℝ)^i)
        have E : |P (i+1) 0 x y| * x^i ≤ price B (i+1) 0 := by
          simpa only [mul_assoc,scale_pow,price] using W'
        have EB : 0 ≤ price B (i+1) 0 := (mul_nonneg (abs_nonneg _) (pow_nonneg hx.1.le _)).trans E
        calc
          _ = x * (|P (i+1) 0 x y| * x^i) := by
            simp only [basis,pow_zero,mul_one,abs_mul,abs_pow,abs_of_pos px,pow_succ];ring
          _ ≤ _ := by simpa only [el,pow_zero,mul_one] using mul_le_mul X E (by positivity) (pow_nonneg hu.1.le k)
    | succ j =>
      have W := wedge_vertical h s.1 j (by omega) (by omega) hx hy hxy
      have WC := mul_le_mul_of_nonneg_right W (by positivity : 0 ≤ (4:ℝ)^s.1*4^j)
      have E : |P s.1 (j+1) x y| * x^s.1 * y^j ≤ price B s.1 (j+1) := by
        calc
          _ = (|P s.1 (j+1) x y| * (x/4)^s.1 * (y/4)^j) * (4^s.1 * 4^j) := by
            rw [←scale_pow x s.1,←scale_pow y j];ring
          _ ≤ kc s.1 * kc j * B * (4^s.1*4^j) := WC
          _ = _ := by cases s.1 <;> rfl
      calc
        _ = y * (|P s.1 (j+1) x y| * x^s.1 * y^j) := by
          simp only [basis,abs_mul,abs_pow,abs_of_pos px,abs_of_pos py,pow_succ];ring
        _ ≤ _ := mul_le_mul Y E (by positivity) (mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg hv.1.le _))
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left H (abs_nonneg _)

theorem horn_jet (r : ℕ) (hr : 0 < r) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℕ, ∀ P : ℕ → ℕ → ℝ → ℝ → ℝ, WedgeProfile (2*r) B P → smoothWedge (2*r) P →
    (∀ x ∈ Ioo (0:ℝ) 1, ∀ y, 0 < y → 2*y ≤ x → |P 0 0 x y| ≤ 1) →
    JetBound r C (fun u : Space 2 => P 0 0 (u 0^r) (horn r (u 0) (u 1))) := by
  let F := fun (s : ℕ × ℕ × ℝ) => |s.2.2| * price B s.1 s.2.1
  let L := fun (m : Fin (r+1) × Fin (r+1)) => total (allTerms r m.1.val m.2.val) F
  obtain ⟨T,hT⟩ := Finite.bddAbove_range L
  obtain ⟨C,hC⟩ := exists_nat_ge T
  refine ⟨C,?_⟩
  intro P hp hj h0
  refine ⟨?_,fun a => entry r P (a 0) (a 1),entry_coherent hj hr,?_,?_⟩
  · intro u hu
    have ⟨hx,hy,hxy⟩ := horn_domain hr (hu 0) (hu 1)
    exact h0 _ hx _ hy hxy
  · funext u
    simp [entry,allTerms,hs,eval,total,basis]
  intro a ha u hu
  let m : Fin (r+1) × Fin (r+1) := (⟨a 0,by have := ha 0;omega⟩,⟨a 1,by have := ha 1;omega⟩)
  let D := u 0^(a 0) * u 1^(a 1)
  have hD : 0 < D := mul_pos (pow_pos (hu 0).1 _) (pow_pos (hu 1).1 _)
  have W := total_abs (allTerms r (a 0) (a 1)) _
    (fun s => D*F s) (fun s hs => coeff_budget hp hB hr h0 (ha 0) (ha 1) (ha 0) (ha 1) hs (hu 0) (hu 1))
  rw [total_mul] at W
  change |eval _ _ / D| ≤ _
  rw [abs_div,abs_of_pos hD,div_le_iff₀ hD,mul_comm (C:ℝ)]
  exact W.trans (mul_le_mul_of_nonneg_left ((hT (mem_range_self m)).trans hC) hD.le)

end EAC.ResultI.Count.HP.Geo.Corner14.Horn
end
