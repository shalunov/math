module
public import StrictRationalEnvelope14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Weighted15
variable {ι:Type} [Fintype ι]

/-- At an SNC crossing, signed slow pole orders have a rational threshold.
Choose the first slope where *any* basis row begins to diverge, rather
than an arbitrary row of positive second order. -/
theorem first_threshold (a b : ι → ℤ) (ha : ∀i,a i≤0) (pos : ∃i,0<b i) :
    ∃ j,0<b j ∧ ∀ i, b j*a i - a j*b i ≤ 0 := by
  classical
  let T := Finset.univ.filter fun i=>0<b i
  let R (i:ι) : ℚ := -(a i:ℚ)/(b i:ℚ)
  have ne : T.Nonempty := by obtain ⟨i,hi⟩ := pos; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,minim⟩ := Finset.exists_min_image T R ne
  have bj := (Finset.mem_filter.mp hj).2
  refine ⟨j,bj,fun i=>?_⟩
  by_cases hi : 0<b i
  · have m := minim i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have v := (div_le_div_iff₀ (by exact_mod_cast bj : (0:ℚ)<b j) (by exact_mod_cast hi : (0:ℚ)<b i)).mp m
    have e : (b j:ℚ)*a i - a j*b i ≤0 := by linarith
    exact_mod_cast e
  · have p := mul_nonpos_of_nonneg_of_nonpos bj.le (ha i)
    have q := mul_nonneg_of_nonpos_of_nonpos (ha j) (not_lt.mp hi)
    omega

/-- Positive integral covering speeds producing the strict gap 0 < 2k < l.
The returned i attains the maximum on ALL basis rows, and its two order
vectors are automatically linearly independent. -/
theorem crossing_weights (l₀ l₁ : ℤ) (h₀ : 0<l₀) (h₁ : 0<l₁) (a b : ι→ℤ)
    (ha : ∀i,a i≤0) (pos : ∃i,0<b i) :
    ∃ (p q : ℕ) (i : ι), 0<p ∧ 0<q ∧
      let k := (p:ℤ)*a i+(q:ℤ)*b i
      let l := (p:ℤ)*l₀+(q:ℤ)*l₁
      0<k ∧ 2*k<l ∧ (∀ h,(p:ℤ)*a h+(q:ℤ)*b h≤k) ∧ 0<b i ∧ 0<l₀*b i-l₁*a i := by
  classical
  obtain ⟨j,bj,bound⟩ := first_threshold a b ha pos
  obtain ⟨s,_,cap⟩ := Finset.exists_max_image Finset.univ b ⟨j,Finset.mem_univ _⟩
  let N := 2*b s+1
  have Nj := cap j (Finset.mem_univ _)
  have npos : 0<N := by dsimp [N]; omega
  let p := N*b j
  let q := N*(-a j)+1
  have pp : 0<p := mul_pos npos bj
  have qq : 0<q := by dsimp [q]; have := mul_nonneg npos.le (neg_nonneg.mpr (ha j)); omega
  let ord (i : ι) := p*a i+q*b i
  have form (i:ι) : ord i=N*(b j*a i-a j*b i)+b i := by dsimp [ord,p,q]; ring
  have small (i:ι) : ord i≤b s :=
    (by rw [form]; linarith [mul_nonpos_of_nonneg_of_nonpos npos.le (bound i),cap i (Finset.mem_univ _)])
  have oj : ord j=b j := by rw [form]; ring
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ ord ⟨j,Finset.mem_univ _⟩
  have ki : 0<ord i := (oj.symm ▸ bj).trans_le (mx j (Finset.mem_univ _))
  have pl : N≤p*l₀ := by
    have bj1 : (1:ℤ)≤b j := by omega
    have l1 : (1:ℤ)≤l₀ := by omega
    have bnd : N≤p := by simpa [p] using (mul_le_mul_of_nonneg_left bj1 npos.le)
    exact bnd.trans (by simpa using (mul_le_mul_of_nonneg_left l1 pp.le))
  have lk : 2*ord i < p*l₀+q*l₁ := by
    have ub := small i
    have above : 2*b s<N := by dsimp [N]; omega
    linarith [mul_pos qq h₁]
  have bi : 0<b i := by
    by_contra! bad
    have hle := mul_nonpos_of_nonneg_of_nonpos pp.le (ha i)
    have hle' := mul_nonpos_of_nonneg_of_nonpos qq.le bad
    change 0<p*a i+q*b i at ki
    omega
  refine ⟨p.toNat,q.toNat,i,by omega,by omega,?_⟩
  simp only [Int.toNat_of_nonneg pp.le,Int.toNat_of_nonneg qq.le]
  exact ⟨ki,lk,fun t=>mx t (Finset.mem_univ _),bi,sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos h₁.le (ha i)).trans_lt (mul_pos h₀ bi))⟩

end EAC.ResultI.Weighted15
end
