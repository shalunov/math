import FirstJump.Majorants.Constraints

/-! # Simultaneous weakly continuous L² majorants -/

noncomputable section
namespace FirstJump.Majorants
open Set TopologicalSpace MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {ι X Ω : Type} [TopologicalSpace X] [TopologicalSpace Ω]
  [MeasurableSpace Ω] (ν : Measure Ω)
  (cap : ι → ℝ) (B : ι → ((X × Cube) × Ω) → ℝ)

/-- A simultaneous solution. The index of a clopen is independent of the
parameter and every row is prepared before a member of a section is selected. -/
structure Family where
  coord : Index ι Ω ↪ ℕ
  L : Set (X × Cube)
  closed : IsClosed L
  sections : ∀ b, ∃ p, (b,p) ∈ L
  H : ι → L → Lp ℝ 2 ν
  weak : ∀ i g, Continuous (fun z => inner ℝ (H i z) g)
  means : ∀ i (z : L) (s : Clopens Ω), (∫ w in (s : Set Ω), H i z w ∂ν) =
    ν.real (s : Set Ω) * (z.val.2 (coord (i,s))).val
  unit : ∀ i z, ∀ᵐ w ∂ν, H i z w ∈ Icc 0 1
  norm₂ : ∀ i z, ‖H i z‖ ≤ 1
  norm₁ : ∀ i z, (∫ w, ‖H i z w‖ ∂ν) ≤ cap i
  dominates : ∀ i z, ∀ᵐ w ∂ν, B i (z.val,w) ≤ H i z w

variable [IsProbabilityMeasure ν] [CompactSpace X] [MetrizableSpace X]
  [BorelSpace Ω] [CompactSpace Ω] [MetrizableSpace Ω]
  [SecondCountableTopology Ω] [TotallyDisconnectedSpace Ω]

/-- Construct a family with a previously specified injection into the shared cube. -/
theorem major_with (e : Index ι Ω ↪ ℕ)
    (hlsc : ∀ i, LowerSemicontinuous (B i))
    (hb : ∀ i z, B i z ∈ Icc 0 1)
    (hm : ∀ i z, (∫ w, B i (z,w) ∂ν) ≤ cap i) :
    ∃ F : Family ν cap B, F.coord = e := by
  let D (i : ι) : Approx (B i) := lscApprox (hlsc i) (hb i)
  let K : Set (Candidate X ι ν) := ⋂ n, {t | Stage ν e cap D n t}
  let L := Prod.fst '' K
  have hL : IsClosed L :=
    ((isClosed_iInter (stage_closed ν e cap D)).isCompact.image continuous_fst).isClosed
  have sections (b : X) : ∃ p, (b,p) ∈ L := by
    let S (n : ℕ) := {t : Candidate X ι ν | t.1.1 = b ∧ Stage ν e cap D n t}
    have hc (n : ℕ) : IsClosed (S n) :=
      (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const).inter
        (stage_closed ν e cap D n)
    obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun _ _ h => ⟨h.1, stage_mono ν e cap D (Nat.le_succ _) h.2⟩)
      (fun n => stage_nonempty ν e cap D hm n b) (hc 0).isCompact hc
    refine ⟨t.1.2, t, mem_iInter.mpr (fun n => (mem_iInter.mp ht n).2), ?_⟩
    exact Prod.ext (mem_iInter.mp ht 0).1 rfl
  have witnesses (z : L) : ∃ q : ι → Ball ν, ∀ n, Stage ν e cap D n (z.val,q) := by
    obtain ⟨z,⟨⟨w,q⟩,hw,rfl⟩⟩ := z
    exact ⟨q, mem_iInter.mp hw⟩
  choose q hq using witnesses
  have means (i : ι) (z : L) (s : Clopens Ω) :
      (∫ w in (s : Set Ω), vector (q z i) w ∂ν) =
        ν.real (s : Set Ω) * (z.val.2 (e (i,s))).val :=
    (hq z 0 i).2.1 s
  have weak (i : ι) : Continuous (fun z : L => q z i) := by
    apply continuous_ball
    intro s
    simp_rw [means]
    exact continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)))
  have dom (i : ι) (z : L) :
      ∀ᵐ w ∂ν, B i (z.val,w) ≤ vector (q z i) w := by
    refine ae_le_of_forall_setIntegral_le ((D i).limit_integ _) (vector_integrable _) ?_
    intro s hs _
    exact le_of_tendsto ((D i).lim_integral z.val)
      (Eventually.of_forall fun n => ((hq z n i).2.2 s hs).1)
  have unit (i : ι) (z : L) : ∀ᵐ w ∂ν, vector (q z i) w ∈ Icc 0 1 := by
    have hi : (vector (q z i) : Ω → ℝ) ≤ᵐ[ν] fun _ => 1 :=
      ae_le_of_forall_setIntegral_le (vector_integrable _) (integrable_const _)
        (fun s hs _ => ((hq z 0 i).2.2 s hs).2)
    filter_upwards [dom i z, hi] with w ha hc
    exact ⟨(hb i (z.val,w)).1.trans ha,hc⟩
  have norm₁ (i : ι) (z : L) : (∫ w, ‖vector (q z i) w‖ ∂ν) ≤ cap i := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hq z 0 i).1
    filter_upwards [unit i z] with w hw
    exact Real.norm_of_nonneg hw.1
  exact ⟨⟨e, L, hL, sections, fun i z => vector (q z i),
    fun i g => (vector_weak g).comp (weak i), means, unit, fun i z => vector_norm (q z i),
    norm₁, dom⟩, rfl⟩

/-- Lemma major, for any countable family on a compact metrizable zero-dimensional
probability space. The only hypotheses on the data are lower semicontinuity,
the pointwise interval bound and the integral budget. -/
theorem major [Countable ι]
    (hlsc : ∀ i, LowerSemicontinuous (B i))
    (hb : ∀ i z, B i z ∈ Icc 0 1)
    (hm : ∀ i z, (∫ w, B i (z,w) ∂ν) ≤ cap i) :
    Nonempty (Family ν cap B) := by
  let _ : Countable (Clopens Ω) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Index ι Ω)
  exact ⟨(major_with ν cap B ⟨e,he⟩ hlsc hb hm).choose⟩

end FirstJump.Majorants

