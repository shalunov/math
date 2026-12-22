module
public import CornerChain14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14
variable {r d : ℕ} {B : ℝ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}

def cap (B : ℝ) : ℕ → ℕ → ℝ
  | 0,0 => 1
  | i+1,0 => growth i * growth 0 * B
  | 0,j+1 => growth 0 * growth j * B
  | i+1,j+1 => max (growth i * growth (j+1) * B) (growth (i+1) * growth j * B)

def fee (B : ℝ) (s t : Leaf) : ℝ := (s.count:ℝ) * t.count * cap B s.idx t.idx

theorem atom_bound (hp : MixedProfile r B P)
    (h0 : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, |P 0 0 x y| ≤ 1)
    (hd : 0 < d) {k l : ℕ} (hk : k ≤ r) (hl : l ≤ r) (hdeg : k+l ≤ d)
    {s t : Leaf} (hs : s ∈ leaves d k) (ht : t ∈ leaves d l)
    {u : Space 2} (hu : cube u) : |atom d P s t u| ≤ fee B s t := by
  rcases invariant hd hs with eq|⟨is,as⟩
  · simp [atom,fee,eq]
  rcases invariant hd ht with eq|⟨jt,at'⟩
  · simp [atom,fee,eq]
  have hp0 : (u 0)^d ∈ Ioo (0:ℝ) 1 :=
    ⟨pow_pos (hu 0).1 _,pow_lt_one₀ (hu 0).1.le (hu 0).2 hd.ne'⟩
  have hp1 : (u 1)^d ∈ Ioo (0:ℝ) 1 :=
    ⟨pow_pos (hu 1).1 _,pow_lt_one₀ (hu 1).1.le (hu 1).2 hd.ne'⟩
  have W : |P s.idx t.idx (u 0^d) (u 1^d)| * u 0^s.pow * u 1^t.pow ≤ cap B s.idx t.idx := by
    cases hsi : s.idx with
    | zero =>
      rw [hsi,Nat.mul_zero] at as
      have ps : s.pow = 0 := by omega
      cases htj : t.idx with
      | zero =>
        rw [htj,Nat.mul_zero] at at'
        have pt : t.pow = 0 := by omega
        simpa only [ps,pt,pow_zero,mul_one,cap] using h0 _ hp0 _ hp1
      | succ j =>
        rw [htj,Nat.mul_succ] at at'
        have h := from_y hp 0 j (by omega) (by omega) hp0 hp1
        simp only [pow_zero,mul_one,← pow_mul] at h
        simp only [ps,pow_zero,mul_one,cap]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hu 1).1.le (hu 1).2.le
          (show d*j ≤ t.pow by omega)) (abs_nonneg _)).trans h
    | succ i =>
      rw [hsi,Nat.mul_succ] at as
      cases htj : t.idx with
      | zero =>
        rw [htj,Nat.mul_zero] at at'
        have pt : t.pow = 0 := by omega
        have h := from_x hp i 0 (by omega) (by omega) hp0 hp1
        simp only [pow_zero,mul_one,← pow_mul] at h
        simp only [pt,pow_zero,mul_one,cap]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hu 0).1.le (hu 0).2.le
          (show d*i ≤ s.pow by omega)) (abs_nonneg _)).trans h
      | succ j =>
        rw [htj,Nat.mul_succ] at at'
        exact weighted_mixed hp i j d s.pow t.pow (by omega) (by omega) hd (by omega) (by omega)
          (by omega) (hu 0) (hu 1)
  unfold atom fee
  rw [abs_mul,abs_mul,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,abs_pow,abs_pow,
    abs_of_pos (hu 0).1,abs_of_pos (hu 1).1]
  calc
    _ = ((s.count:ℝ)*t.count) * (|P s.idx t.idx (u 0^d) (u 1^d)| * u 0^s.pow * u 1^t.pow) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left W (by positivity)

/-- A genuinely bivariate corner chart. The constant is chosen before the
    profile and is independent of its coefficients. The two coordinates are
    reparametrized positively and simultaneously by the same power. -/
theorem power_jet (r : ℕ) (hr : 0 < r) (B : ℝ) :
    ∃ C : ℕ, ∀ P : ℕ → ℕ → ℝ → ℝ → ℝ, MixedProfile r B P → Joint r P →
    (∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, |P 0 0 x y| ≤ 1) →
    JetBound r C (fun u : Space 2 => P 0 0 (u 0^(2*r)) (u 1^(2*r))) := by
  let d := 2*r
  have hd : 0 < d := by unfold d;omega
  let L := fun (k l : ℕ) => total (leaves d k) (fun s => total (leaves d l) (fee B s))
  obtain ⟨T,hT⟩ := Finite.bddAbove_range (fun m : Fin (r+1) × Fin (r+1) => L m.1.val m.2.val)
  obtain ⟨C,hC⟩ := exists_nat_ge T
  refine ⟨C,?_⟩
  intro Q hp hj h0
  refine ⟨fun u hu => h0 _ ⟨pow_pos (hu 0).1 _,pow_lt_one₀ (hu 0).1.le (hu 0).2 hd.ne'⟩ _
    ⟨pow_pos (hu 1).1 _,pow_lt_one₀ (hu 1).1.le (hu 1).2 hd.ne'⟩,
    expansion d Q, expansion_coherent hj hd, ?_, ?_⟩
  · funext u
    simp [expansion,leaves,total,atom,d]
  intro a ha u hu
  have H := total_abs (leaves d (a 0))
    (fun s => total (leaves d (a 1)) (fun t => atom d Q s t u))
    (fun s => total (leaves d (a 1)) (fee B s))
    (fun s hs => total_abs (leaves d (a 1)) _ _ (fun t ht => atom_bound hp h0 hd (ha 0) (ha 1)
      (show a 0 + a 1 ≤ d by unfold d; have := ha 0; have := ha 1; omega) hs ht hu))
  let m : Fin (r+1) × Fin (r+1) := (⟨a 0,by have := ha 0;omega⟩,⟨a 1,by have := ha 1;omega⟩)
  exact H.trans ((hT (mem_range_self m)).trans hC)

end EAC.ResultI.Count.HP.Geo.Corner14
end
