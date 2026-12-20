module

public import SKR102FiniteSpinOscillatorTraceMass
public import SKR102IndexedSlabTraceCut

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp
namespace SK.PhysicalRenewal.Mehl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def r102JoinedFlipInsertions (X Y : ℕ→E→L[ℝ] E) (n k : ℕ) : E→L[ℝ] E :=
  if k≤n then X k else if k=n+1 then ContinuousLinearMap.id ℝ E else Y (k-(n+1))

omit [CompleteSpace E] in
private theorem r102_indexed_two_slab_prefix (D D' X Y : ℕ→E→L[ℝ] E) (n k : ℕ) (hk : k≤n) :
    r102IndexedHeatWord (twoSlabLengths D D' n) (r102JoinedFlipInsertions X Y n) k=
      r102IndexedHeatWord D X k := by
  induction k with
  | zero => simp [r102IndexedHeatWord,twoSlabLengths]
  | succ k h =>
    simp only [r102IndexedHeatWord,twoSlabLengths,if_pos hk,r102JoinedFlipInsertions,
      h (Nat.le_trans (Nat.le_succ _) hk)]

omit [CompleteSpace E] in
theorem r102_two_ordered_slab_word_join (D D' X Y : ℕ→E→L[ℝ] E) (n m : ℕ) :
    r102IndexedHeatWord (twoSlabLengths D D' n) (r102JoinedFlipInsertions X Y n) (n+1+m)=
      (r102IndexedHeatWord D' Y m).comp (r102IndexedHeatWord D X n) := by
  induction m with
  | zero =>
    have hn : ¬n+1≤n := by omega
    change r102IndexedHeatWord (twoSlabLengths D D' n) (r102JoinedFlipInsertions X Y n) (n+1)=_
    rw [r102IndexedHeatWord,r102IndexedHeatWord,twoSlabLengths,if_neg hn,Nat.sub_self,
      r102JoinedFlipInsertions,if_neg hn,if_pos rfl,r102_indexed_two_slab_prefix D D' X Y n n le_rfl]
    simp
  | succ k h =>
    have hn : ¬n+1+k+1≤n := by omega
    have he : n+1+k+1≠n+1 := by omega
    have hs : n+1+k+1-(n+1)=k+1 := by omega
    change r102IndexedHeatWord (twoSlabLengths D D' n) (r102JoinedFlipInsertions X Y n) (n+1+k+1)=_
    rw [r102IndexedHeatWord,h,r102IndexedHeatWord,twoSlabLengths,if_neg hn,hs,
      r102JoinedFlipInsertions,if_neg hn,if_neg he,hs]
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc]

variable {σ J I : Type*} [Fintype σ] [Fintype J]

def r102SpinBathSlabHeat {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (b : HilbertBasis (σ×(J→ℕ)) ℝ E) {offset : σ→ℝ}
    {C : ℝ} (hC : ∀s,-C≤offset s) (t : ℝ) : E→L[ℝ] E :=
  spectralOrbit b (r102WalshBathEnergy Ω offset) (r102_walsh_bath_energy_floor hΩ hC) t

def r102ManyBodyTraceConstant (σ : Type*) [Fintype σ] (β C : ℝ) : ℝ :=
  2*Real.exp (3*β*C)*(Fintype.card σ:ℝ)

theorem r102_many_body_trace_constant_nonneg (σ : Type*) [Fintype σ] (β C : ℝ) :
    0≤r102ManyBodyTraceConstant σ β C := by unfold r102ManyBodyTraceConstant; positivity

/-- Absolute occupation diagonal of any fixed two-slab word. The two
actual diagonal heat frames can differ; there is no equality of
spectral bases at the seam. The denominator is the single free
normal-ordered oscillator partition at the full circle time. -/
theorem r102_two_slab_many_body_normalized_abs {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (a : HilbertBasis I ℝ E)
    (b₀ b₁ : HilbertBasis (σ×(J→ℕ)) ℝ E) {C : ℝ} (hC₀ : 0≤C)
    {offset₀ offset₁ : σ→ℝ} (hC₁ : ∀s,-C≤offset₀ s) (hC₂ : ∀s,-C≤offset₁ s)
    (X Y : ℕ→E→L[ℝ] E) (hX : ∀i,‖X i‖≤1) (hY : ∀i,‖Y i‖≤1)
    (d e : ℕ→ℝ) (hd : ∀i,0<d i) (he : ∀i,0<e i) (n m : ℕ) :
    let β := orderedClockSum d n+orderedClockSum e m
    let T₀ := r102IndexedHeatWord (fun i=>r102SpinBathSlabHeat hΩ b₀ hC₁ (d i)) X n
    let T₁ := r102IndexedHeatWord (fun i=>r102SpinBathSlabHeat hΩ b₁ hC₂ (e i)) Y m
    (∑' q,ENNReal.ofReal |⟪a q,T₁ (T₀ (a q))⟫_ℝ/r102FreeBathPartition Ω β|)≤
      ENNReal.ofReal (r102ManyBodyTraceConstant σ β C*
        ((n:ℝ)+(m:ℝ)+2)^Fintype.card J) := by
  intro β T₀ T₁
  let D := fun i=>r102SpinBathSlabHeat hΩ b₀ hC₁ (d i)
  let D' := fun i=>r102SpinBathSlabHeat hΩ b₁ hC₂ (e i)
  let ds := twoSlabLengths d e n
  let M := Real.exp (β*C)*(Fintype.card σ:ℝ)*
    (n+1+m+1:ℝ)^Fintype.card J*r102FreeBathPartition Ω β
  have hds (i : ℕ) : 0<ds i := by
    unfold ds twoSlabLengths
    split
    · exact hd _
    · exact he _
  have hs : (∑ i : Fin (n+1+m+1),ds i)=β := by
    change (∑ i : Fin (n+1+m+1),ds i)=orderedClockSum d n+orderedClockSum e m
    rw [←twoSlab_clockSum d e n m,Finset.sum_fin_eq_sum_range]
    unfold orderedClockSum ds
    exact Finset.sum_congr rfl fun i hi=>by simp only [dif_pos (Finset.mem_range.mp hi)]
  have hβ : 0<β := by
    rw [←hs]
    exact Finset.sum_pos (fun i _=>hds i) Finset.univ_nonempty
  have Hz := r102_free_bath_partition_pos hΩ hβ
  have hlen (i : ℕ) : ‖twoSlabLengths D D' n i‖≤Real.exp (C*ds i) := by
    unfold D D' ds twoSlabLengths
    split
    · simpa only [r102SpinBathSlabHeat,spectralOrbit,max_eq_left (hd i).le,mul_comm] using
        realSpectralHeat_norm_le b₀ (r102WalshBathEnergy Ω offset₀)
          (r102_walsh_bath_energy_floor hΩ hC₁) (hd i).le
    · simpa only [r102SpinBathSlabHeat,spectralOrbit,max_eq_left (he (i-(n+1))).le,mul_comm] using
        realSpectralHeat_norm_le b₁ (r102WalshBathEnergy Ω offset₁)
          (r102_walsh_bath_energy_floor hΩ hC₂) (he (i-(n+1))).le
  have hmark (i : ℕ) : ‖r102JoinedFlipInsertions X Y n i‖≤1 := by
    unfold r102JoinedFlipInsertions
    split
    · exact hX _
    split
    · exact ContinuousLinearMap.norm_id_le
    · exact hY _
  have hgap (i : Fin (n+1+m+1)) (hi : ds i≤β) (hg : β≤((n+1+m:ℕ)+1:ℝ)*ds i) :
      ∃ S : E→L[ℝ] E,twoSlabLengths D D' n i=(ContinuousLinearMap.adjoint S).comp S ∧
        hsMass a S≤ENNReal.ofReal M := by
    have H (b : HilbertBasis (σ×(J→ℕ)) ℝ E) (off : σ→ℝ) (hc : ∀s,-C≤off s)
        {t : ℝ} (ht : 0<t) (htβ : t≤β) (hg' : β≤((n+1+m+1:ℕ):ℝ)*t) :
        ∃ S : E→L[ℝ] E,r102SpinBathSlabHeat hΩ b hc t=(ContinuousLinearMap.adjoint S).comp S ∧
          hsMass a S≤ENNReal.ofReal M := by
      let S := realSpectralHeat b (r102WalshBathEnergy Ω off)
        (r102_walsh_bath_energy_floor hΩ hc) (show 0≤t/2 by positivity)
      refine ⟨S,?_,?_⟩
      · simpa only [r102SpinBathSlabHeat,spectralOrbit,max_eq_left ht.le,S] using
          realSpectralHeat_half_split b (r102WalshBathEnergy Ω off)
            (r102_walsh_bath_energy_floor hΩ hc) ht.le
      · simpa only [S,M,Nat.cast_add,Nat.cast_one] using
          r102_finite_spin_bath_trace_mass hΩ a b hC₀ hc ht hβ htβ (n+1+m+1) hg'
    unfold D D' twoSlabLengths
    unfold ds twoSlabLengths at hi hg
    by_cases H₀ : (i:ℕ)≤n
    · simp only [if_pos H₀] at hi hg ⊢
      exact H b₀ offset₀ hC₁ (hd i) hi (by simpa only [Nat.cast_add,Nat.cast_one] using hg)
    · simp only [if_neg H₀] at hi hg ⊢
      exact H b₁ offset₁ hC₂ (he ((i:ℕ)-(n+1))) hi (by simpa only [Nat.cast_add,Nat.cast_one] using hg)
  have AP := r102_indexed_heat_word_absolute a hC₀ (n+1+m) hds hs hlen hmark hgap
  simp_rw [r102_two_ordered_slab_word_join,ContinuousLinearMap.comp_apply] at AP
  have Z (x : ℝ) : ENNReal.ofReal |x/r102FreeBathPartition Ω β|=
      ENNReal.ofReal (r102FreeBathPartition Ω β)⁻¹*ENNReal.ofReal |x| := by
    rw [abs_div,abs_of_pos Hz,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr Hz.le)]
  simp_rw [Z,ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl AP).trans_eq ?_
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr Hz.le)]
  unfold M r102ManyBodyTraceConstant
  congr 1
  rw [show Real.exp (3*β*C)=(Real.exp (C*β))^2*Real.exp (β*C) by
    rw [pow_two,←Real.exp_add,←Real.exp_add]
    congr 1
    ring]
  field_simp [Hz.ne']
  rw [show (n:ℝ)+1+(m:ℝ)+1=(n:ℝ)+m+2 by ring]

#print axioms r102_two_ordered_slab_word_join
#print axioms r102_two_slab_many_body_normalized_abs
end SK.PhysicalRenewal.Mehl
