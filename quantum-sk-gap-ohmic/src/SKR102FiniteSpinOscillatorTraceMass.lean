module

public import SKSpectralHeatSplit
public import SKFockGeometric

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped ENNReal InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl

private theorem tsum_product_on_fin_eq {n : ℕ} (p : Fin n→ℕ→ℝ)
    (h₀ : ∀ j m,0≤p j m) (hp : ∀ j,Summable (p j)) :
    (∑' q : Fin n→ℕ,∏ j,p j (q j))=∏ j,∑' m,p j m := by
  induction n with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)
    rw [←e.tsum_eq]
    simp only [e,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    have hs := SKFock.summable_product_on_fin (fun j=>p j.succ)
      (fun j=>h₀ j.succ) (fun j=>hp j.succ)
    have ht := ((hp 0).mul_of_nonneg hs (h₀ 0)
      (fun q=>Finset.prod_nonneg fun j _=>h₀ j.succ (q j)))
    rw [ht.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right,ih _ (fun j=>h₀ j.succ) (fun j=>hp j.succ)]

private theorem tsum_product_on_fintype_eq {J : Type*} [Fintype J] (p : J→ℕ→ℝ)
    (h₀ : ∀ j m,0≤p j m) (hp : ∀ j,Summable (p j)) :
    (∑' q : J→ℕ,∏ j,p j (q j))=∏ j,∑' m,p j m := by
  classical
  let e := (Fintype.equivFin J).symm
  let E := Equiv.piCongrLeft (fun _ : J=>ℕ) e
  rw [←E.tsum_eq]
  have he (q : Fin (Fintype.card J)→ℕ) :
      (∏ j,p j (E q j))=∏ j,p (e j) (q j) := by
    symm
    apply Finset.prod_equiv e (by simp)
    intro j _
    simp [E]
  simp_rw [he]
  rw [tsum_product_on_fin_eq _ (fun j=>h₀ (e j)) (fun j=>hp (e j))]
  exact Finset.prod_equiv e (by simp) (fun j _=>rfl)

/-- The one shared normal-ordered free bath trace, with no spin,
coupling, or slab-dependent factor. -/
def r102FreeBathPartition {J : Type*} [Fintype J] (Ω : J→ℝ) (β : ℝ) : ℝ :=
  ∏ j,(1-Real.exp (-β*Ω j))⁻¹

theorem r102_free_bath_partition_pos {J : Type*} [Fintype J] {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) {β : ℝ} (hβ : 0<β) : 0<r102FreeBathPartition Ω β := by
  refine Finset.prod_pos (fun j _=>inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (hΩ j)

theorem r102_free_bath_partition_exact {J : Type*} [Fintype J] {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t) :
    let f := fun (q : J→ℕ)=>Real.exp (-t*∑ j,Ω j*(q j:ℝ))
    Summable f ∧ (∑' q,f q)=r102FreeBathPartition Ω t := by
  intro f
  let p (j : J) (q : ℕ) := (Real.exp (-t*Ω j))^q
  have h₀ (j : J) (q : ℕ) : 0≤p j q := by unfold p; positivity
  have hh (j : J) : Real.exp (-t*Ω j)<1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hΩ j))
  have hs (j : J) : Summable (p j) := summable_geometric_of_lt_one (Real.exp_pos _).le (hh j)
  have hf (q : J→ℕ) : f q=∏ j,p j (q j) := by
    unfold f
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    change Real.exp (-t*(Ω j*(q j:ℝ)))=(Real.exp (-t*Ω j))^(q j)
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [show f=(fun q=>∏ j,p j (q j)) from funext hf]
  refine ⟨SKFock.summable_product_on_finite p h₀ hs,?_⟩
  rw [tsum_product_on_fintype_eq p h₀ hs]
  exact Finset.prod_congr rfl (fun j _=>tsum_geometric_of_lt_one (Real.exp_pos _).le (hh j))

private theorem one_sub_pow_le_nat_mul {x : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) (k : ℕ) :
    1-x^k≤(k:ℝ)*(1-x) := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Nat.cast_succ,pow_succ]
    have hk₁ := pow_le_one₀ hx₀ hx₁ (n:=k)
    nlinarith only [hk,mul_le_mul_of_nonneg_right hk₁ (sub_nonneg.mpr hx₁)]

/-- The exact free trace ratio at a longest gap is bounded by one
power of the gap count per oscillator, including zero physical modes. -/
theorem r102_free_bath_partition_gap_bound {J : Type*} [Fintype J] {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) {t β : ℝ} (ht : 0<t) (hβ : 0<β) (k : ℕ)
    (hgap : β≤(k:ℝ)*t) :
    r102FreeBathPartition Ω t≤(k:ℝ)^Fintype.card J*r102FreeBathPartition Ω β := by
  classical
  have H (j : J) : (1-Real.exp (-t*Ω j))⁻¹ ≤
      (k:ℝ)*(1-Real.exp (-β*Ω j))⁻¹ := by
    have e (v : ℝ) (hv : 0<v) : Real.exp (-v*Ω j)<1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hv) (hΩ j))
    have h1 := one_sub_pow_le_nat_mul (Real.exp_pos (-t*Ω j)).le (e t ht).le k
    have h2 : (Real.exp (-t*Ω j))^k≤Real.exp (-β*Ω j) := by
      rw [←Real.exp_nat_mul,Real.exp_le_exp]
      have hh := mul_le_mul_of_nonneg_right hgap (hΩ j).le
      nlinarith only [hh]
    have h3 := (sub_le_sub_left h2 1).trans h1
    rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ (sub_pos.mpr (e t ht)) (sub_pos.mpr (e β hβ))).mpr (by simpa using h3)
  unfold r102FreeBathPartition
  rw [←Finset.card_univ,←Finset.prod_const,←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _=>inv_nonneg.mpr (sub_nonneg.mpr
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hΩ j))).le)) (fun j _=>H j)

def r102WalshBathEnergy {σ J : Type*} [Fintype J] (Ω : J→ℝ) (offset : σ→ℝ)
    (p : σ×(J→ℕ)) : ℝ := (∑ j,Ω j*(p.2 j:ℝ))+offset p.1

theorem r102_walsh_bath_energy_floor {σ J : Type*} [Fintype J] {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) {offset : σ→ℝ} {C : ℝ} (hC : ∀s,-C≤offset s)
    (p : σ×(J→ℕ)) : -C≤r102WalshBathEnergy Ω offset p := by
  unfold r102WalshBathEnergy
  exact (hC p.1).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _=>mul_nonneg (hΩ j).le (Nat.cast_nonneg _)))

theorem r102_finite_spin_bath_trace_mass {σ J I E : Type*} [Fintype σ] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b : HilbertBasis (σ×(J→ℕ)) ℝ E)
    {offset : σ→ℝ} {C : ℝ} (hC₀ : 0≤C) (hC : ∀s,-C≤offset s)
    {t β : ℝ} (ht : 0<t) (hβ : 0<β) (htβ : t≤β) (k : ℕ) (hgap : β≤(k:ℝ)*t) :
    hsMass a (realSpectralHeat b (r102WalshBathEnergy Ω offset)
      (r102_walsh_bath_energy_floor hΩ hC) (show 0≤t/2 by positivity)) ≤
      ENNReal.ofReal (Real.exp (β*C)*(Fintype.card σ:ℝ)*
        (k:ℝ)^Fintype.card J*r102FreeBathPartition Ω β) := by
  rw [realSpectralHeat_basis_mass,show t/2+t/2=t by ring]
  obtain ⟨hF,hSum⟩ := r102_free_bath_partition_exact hΩ ht
  dsimp only at hF hSum
  let f (s : σ) := Real.exp (-t*offset s)
  let g (q : J→ℕ) := Real.exp (-t*∑ j,Ω j*(q j:ℝ))
  have he (p : σ×(J→ℕ)) :
      Real.exp (-t*r102WalshBathEnergy Ω offset p)=f p.1*g p.2 := by
    unfold r102WalshBathEnergy f g
    rw [←Real.exp_add]
    congr 1
    ring
  have hS := (hasSum_fintype f).summable.mul_of_nonneg hF
    (fun _=>Real.exp_nonneg _) (fun _=>Real.exp_nonneg _)
  simp_rw [he]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun p=>mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hS,
    hS.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right,tsum_fintype,hSum]
  have hfs : (∑ s,f s)≤Real.exp (β*C)*(Fintype.card σ:ℝ) := by
    calc
      _ ≤ ∑ _ : σ,Real.exp (β*C) := Finset.sum_le_sum fun s _=>by
        apply Real.exp_le_exp.mpr
        have p := mul_le_mul_of_nonneg_left (hC s) ht.le
        have q := mul_le_mul_of_nonneg_right htβ hC₀
        nlinarith only [p,q]
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  apply ENNReal.ofReal_le_ofReal
  have hgrad := r102_free_bath_partition_gap_bound hΩ ht hβ k hgap
  exact (mul_le_mul hfs hgrad (r102_free_bath_partition_pos hΩ ht).le (by positivity)).trans_eq (by ring)

#print axioms r102_free_bath_partition_exact
#print axioms r102_free_bath_partition_gap_bound
#print axioms r102_finite_spin_bath_trace_mass
end SK.PhysicalRenewal.Mehl
