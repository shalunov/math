module

public import SKR102FixedGenericPhase

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- A positive generic perturbation of arbitrarily small total strength,
 with a *recoverable dense support*. All reference marks are obtained by
 deleting exactly one positive mode; there is no subtraction of an
 oscillator absent from the physical bath. -/
structure R102DensePresentGenericFamily {Γ β : ℝ} (hb : 0<β) (K : Kern) (ε : ℝ) where
  L : Kern
  freq : ℕ→ℝ
  strength : ℕ→ℝ
  other : ℕ→Kern
  freq_pos : ∀ i,0<freq i
  str_pos : ∀ i,0<strength i
  dense_positive : Ioi (0:ℝ) ⊆ closure (range freq)
  sum_str : Summable strength
  total_lt : (∑' i,strength i)<ε
  norm_lt : ‖L‖<ε
  mode_sum : HasSum (fun i=>strength i • probeMark hb (freq i)) L
  other_sum : ∀ i,HasSum (fun j=>if j=i then (0:Kern) else strength j • probeMark hb (freq j))
    (other i-K)
  same_mark : ∀ i,K+L=other i+strength i • probeMark hb (freq i)
  common : CommonProbes β (physicalF Γ β) (K+L)

/-- Strengthened exact generic-family constructor. The old existence of
 PositiveHarmonics deliberately forgets the density and the complementary
 bath, which the modulated finite trace needs. -/
theorem r102_dense_present_generic_family {Γ β ε : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (he : 0<ε) : Nonempty (R102DensePresentGenericFamily (Γ:=Γ) hb K ε) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℚ×ℕ)
  let v := fun (q : ℚ) (j : ℕ)=>|(q:ℝ)|+1/((j:ℝ)+1)
  let w := fun i=>v (f i).1 (f i).2
  let J := fun i=>probeMark hb (w i)
  have b (i) : ‖J i‖≤1 := probe_cap hb _
  obtain ⟨x,e⟩ := generic_family hg hb (physicalF_exact hg hb) K he b
  obtain ⟨a,c,p,t⟩ := multi_budget he b x
  let L := multiMark ε J x
  let s := fun i=>intensity ε i (x i)
  let other := fun i=>K+(L-s i • J i)
  have lim (q : ℚ) : Tendsto (v q) atTop (𝓝 |(q:ℝ)|) := by
    simpa only [v,add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add |(q:ℝ)|
  have hd (y : ℝ) : |y|∈closure (range w) := by
    refine Rat.denseRange_cast.induction_on y (p:=fun r:ℝ=>|r|∈closure (range w))
      (isClosed_closure.preimage continuous_abs) (fun q=>?_)
    apply isClosed_closure.mem_of_tendsto (lim q)
    apply Eventually.of_forall
    intro j
    obtain ⟨k,hk⟩ := hf (q,j)
    exact subset_closure ⟨k,by simp only [w,hk]⟩
  have hs : HasSum (fun i=>s i • J i) L := p.hasSum
  refine ⟨⟨L,w,s,other,fun i=>by unfold w v;positivity,
    fun i=>intensity_pos he _ _,fun y hy=>by simpa only [abs_of_pos (show 0<y from hy)] using hd y,
    a,c,t,hs,?_,fun i=>by dsimp only [other]; abel,?_⟩⟩
  · intro i
    have d := hs.sub (hasSum_ite_eq i (s i • J i))
    have ee : (fun j=>s j • J j - (if j=i then s i • J i else 0)) =
        (fun j=>if j=i then 0 else s j • J j) := by
      funext j
      by_cases h : j=i <;> simp [h]
    rw [ee] at d
    simpa only [other,add_sub_cancel_left] using d
  · intro D d Y y ω
    have hD := osc_cont hb ((Lp.memLp D).integrable (by norm_num))
    have hY := osc_cont hb ((Lp.memLp Y).integrable (by norm_num))
    refine Rat.denseRange_cast.induction_on ω (isClosed_eq hD hY) (fun q=>?_)
    have eq (i : ℕ) : oscProbe β D (v q i)=oscProbe β Y (v q i) := by
      obtain ⟨k,hk⟩ := hf (q,i)
      simpa only [J,w,hk,probe_pair] using e D d Y y k
    have res := tendsto_nhds_unique (((hD.tendsto _).comp (lim q)).congr eq)
      ((hY.tendsto _).comp (lim q))
    simpa only [oscProbe,oscillator,abs_abs] using res

/-- No genericity, density or positivity premise remains to be invented
 after constructing the mark. The remaining physical input is exactly
 the finite same-mark/two-slab trace inequality (on the actual complement). -/
def R102DensePresentGenericFamily.withTrace {Γ β ε : ℝ} {hb : 0<β} {K : Kern}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K ε)
    (tr : ∀ i,∀ b∈Icc (0:ℝ) 1,R102OriginalTwoSlabPressureBound Γ β hb
        (f.other i) (f.strength i) (f.freq i) b) :
    R102OriginalPresentModesWithFiniteTrace Γ β hb (K+f.L) :=
  ⟨f.freq,f.strength,f.other,f.freq_pos,f.str_pos,f.same_mark,f.dense_positive,tr⟩

#print axioms r102_dense_present_generic_family
#print axioms R102DensePresentGenericFamily.withTrace
end SK
