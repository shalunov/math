module
public import SKColdFixedWindingExhaustion
public import SKColdPhysicalCenteredWinding
public import SKColdWindingResidueEquiv
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

/-- The original full, normalized cyclic mesh covariance appearing
    in the uncut physical cover. -/
def windingCircleMesh (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m) (Γ : ℝ)
    (K : ℝ→ℝ) (z : ℕ→ℤ) (m : ℕ) : ℝ≥0∞ :=
  letI : NeZero (r m) := ⟨(hr m).ne'⟩
  ENNReal.ofReal (spinExpect
    (summablePeriodAction physicalDisp (physicalDispJ Γ (g.step m) K))
    (endpointParity (0:ZMod (r m)) (project (r m) (z m))))

def windingSequence (r : ℕ→ℕ) (z : ℕ→ℤ) (k : ℤ) (m : ℕ) : ℤ :=
  z m+(r m:ℤ)*k

theorem windingCircleMesh_cover (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    {Γ : ℝ} (hΓ : 0<Γ) {K : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (z : ℕ→ℤ) (m : ℕ) :
    windingCircleMesh g r hr Γ K z m ≤
      ∑' k : ℤ,fixedWindingLine g r hr Γ K (windingSequence r z k) m := by
  let : NeZero (r m) := ⟨(hr m).ne'⟩
  have h := actual_summable_mesh_cover_to_freeCutSup (r:=r m) hΓ (g.pos m) hI he hn hm
    (project (r m) (z m))
  have heq : (∑' k : ℤ,fixedWindingLine g r hr Γ K (windingSequence r z k) m) =
      ∑' c : {y : ℤ // project (r m) y=project (r m) (z m)},
        physicalLineFreeCutSup (r:=r m) Γ (g.step m) K c.val :=
    (windingResidueEquiv (r m) (hr m) (z m)).tsum_eq
      (fun c : {y : ℤ // project (r m) y=project (r m) (z m)} =>
        physicalLineFreeCutSup (r:=r m) Γ (g.step m) K c.val)
  rw [heq]
  exact h

private def windHead (M : ℕ) (f : ℤ→ℝ≥0∞) : ℝ≥0∞ :=
  (∑ k∈Finset.range M,f (k:ℤ)) + (∑ k∈Finset.range M,f (-((k:ℤ)+1)))

set_option maxHeartbeats 800000 in
private theorem ennreal_range_tail (M : ℕ) (f : ℕ→ℝ≥0∞) :
    (∑' k : ℕ,f k) = (∑ k∈Finset.range M,f k) + ∑' k : ℕ,f (M+k) := by
  have e : ((∑ k∈Finset.range M,f k)+(∑' k : ℕ,f (k+M))) = ∑' k : ℕ,f k :=
    Summable.sum_add_tsum_nat_add' (f:=f) (k:=M) ENNReal.summable
  rw [← e]
  congr 1
  apply tsum_congr
  intro k
  rw [Nat.add_comm]

private theorem windingSum_split (M : ℕ) (f : ℤ→ℝ≥0∞) :
    (∑' k : ℤ,f k) = windHead M f +
      ((∑' k : ℕ,f ((M+k:ℕ):ℤ))+(∑' k : ℕ,f (-(((M+k:ℕ):ℤ)+1)))) := by
  rw [tsum_of_nat_of_neg_add_one (f:=f) ENNReal.summable ENNReal.summable]
  rw [ennreal_range_tail M (fun k : ℕ=>f (k:ℤ)),
    ennreal_range_tail M (fun k : ℕ=>f (-((k:ℤ)+1)))]
  unfold windHead
  ac_rfl

private theorem windingShift_negative_tail_le (M : ℕ) (f : ℤ→ℝ≥0∞) :
    (∑' k : ℕ,f (-(((M+k:ℕ):ℤ)+1))) ≤ ∑' k : ℕ,f (-((M+k:ℕ):ℤ)) := by
  have h := ennreal_range_tail 1 (fun k : ℕ=>f (-((M+k:ℕ):ℤ)))
  have e (k : ℕ) : -(((M+k:ℕ):ℤ)+1) = -((M+(1+k):ℕ):ℤ) := by push_cast;ring
  simp_rw [e]
  rw [h]
  exact le_add_of_nonneg_left zero_le

/-- Pass finitely many actual winding images, then use the single
    uniform two-sided winding tail. No interchange of an uncontrolled
    infinite summation and the physical mesh limit is used. -/
theorem continuum_cover_of_fixed_images {lim : ℝ≥0∞}
    {A : ℕ→ℝ≥0∞} {F : ℕ→ℤ→ℝ≥0∞} {G : ℤ→ℝ≥0∞}
    (hA : Tendsto A atTop (𝓝 lim))
    (hcover : ∀ᶠ m in atTop,A m≤∑' k : ℤ,F m k)
    (himage : ∀ k,Tendsto (fun m=>F m k) atTop (𝓝 (G k)))
    (hTail : ∀ ε : ℝ≥0∞, 0<ε → ∃ M : ℕ, ∀ᶠ m in atTop,
      (∑' k : ℕ,F m ((M+k:ℕ):ℤ))+(∑' k : ℕ,F m (-((M+k:ℕ):ℤ)))≤ε) :
    lim≤∑' k : ℤ,G k := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨M,hM⟩ := hTail (ε:ℝ≥0∞) (by exact_mod_cast hε)
  have hHead : Tendsto (fun m=>windHead M (F m)) atTop (𝓝 (windHead M G)) := by
    unfold windHead
    exact (tendsto_finsetSum (Finset.range M) (fun k _=>himage (k:ℤ))).add
      (tendsto_finsetSum (Finset.range M) (fun k _=>himage (-((k:ℤ)+1))))
  have hc : lim≤windHead M G+(ε:ℝ≥0∞) := by
    apply le_of_tendsto_of_tendsto hA (hHead.add tendsto_const_nhds)
    filter_upwards [hcover,hM] with m hm ht
    calc
      _ ≤ _ := hm
      _ = _ := windingSum_split M (F m)
      _ ≤ _ := add_le_add le_rfl
        ((add_le_add le_rfl (windingShift_negative_tail_le M (F m))).trans ht)
  exact hc.trans (add_le_add
    (by rw [windingSum_split M G]; exact le_add_of_nonneg_right zero_le) le_rfl)

/-- Final mesh-to-continuum cover at fixed β. The finite Gibbs-to-renewal
    domination and the actual cyclic normalized trace limit are explicit.
    All winding tails and the passage of the sum are discharged here. -/
theorem actual_continuum_cover_of_winding_limits
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (z : ℕ→ℤ) (t : ℝ) (hsc : ∀ m,β=g.step m*r m)
    (hcent : ∀ᶠ m in atTop, |(z m:ℝ)|≤(r m:ℝ)/2)
    {L : ℝ≥0∞}
    (hcyc : Tendsto (windingCircleMesh g r hr Γ K z) atTop (𝓝 L))
    (hdom : ∀ᶠ m in atTop, ∀ k : ℤ,
      fixedWindingLine g r hr Γ K (windingSequence r z k) m ≤
        physicalRenewal Γ K (g.step m) (windingSequence r z k m)/ENNReal.ofReal (g.step m))
    (himage : ∀ k : ℤ,Tendsto
      (fixedWindingLine g r hr Γ K (windingSequence r z k)) atTop
      (𝓝 (freeWindowSup μ K (t+(k:ℝ)*β)))) :
    L≤∑' k : ℤ,freeWindowSup μ K (t+(k:ℝ)*β) := by
  apply continuum_cover_of_fixed_images hcyc
    (Eventually.of_forall (windingCircleMesh_cover g r hr hΓ hI he hn hm z)) himage
  intro ε hε
  obtain ⟨h₀,h₀p,hW⟩ := physicalCenteredWinding_uniform hΓ hβ hI he hn hm hs
  obtain ⟨M,hM⟩ := hW ε hε
  refine ⟨M,?_⟩
  filter_upwards [hcent,hdom,g.fine.eventually (gt_mem_nhds h₀p)] with m hz hd hfine
  have hApp := hM (g.step m) (r m) (z m) (g.pos m) hfine.le (hr m) (hsc m) hz
  have hp := ENNReal.tsum_le_tsum fun k : ℕ=>hd ((M+k:ℕ):ℤ)
  have hn' := ENNReal.tsum_le_tsum fun k : ℕ=>hd (-((M+k:ℕ):ℤ))
  exact (add_le_add hp hn').trans
    (by simpa only [windingSequence,mul_neg,← sub_eq_add_neg] using hApp)

end SKCold
end

#print axioms SKCold.windingCircleMesh_cover
#print axioms SKCold.continuum_cover_of_fixed_images
#print axioms SKCold.actual_continuum_cover_of_winding_limits
