module
public import StrictTropicalSections14
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

theorem ker_dimension (A : Rows 2 (d+2)) (hi : Indep A) :
    finrank ℝ (realRows A).ker = d := by
  have h := (realRows A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (real_rank A hi)] at h
  simp at h
  omega

theorem whole_of_open {U : Set (Fin d → ℝ)} (hn : U.Nonempty) (op : IsOpen U)
    (H : Submodule ℝ (Fin d → ℝ)) (sub : U ⊆ H) : H = ⊤ :=
  H.eq_top_of_nonempty_interior' (hn.mono (op.subset_interior_iff.mpr sub))

theorem dense_compl_space (H : Submodule ℝ (Fin d → ℝ)) (hn : H ≠ ⊤) : Dense ((↑H : Set (Fin d → ℝ))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  exact Set.not_nonempty_iff_eq_empty.mp fun he => hn (H.eq_top_of_nonempty_interior' he)

/-- Any codimension-two actual toric fibre has a regular top flat, in
arbitrary ambient dimension. Its integral normal rows are genuinely
independent, and the stated flat is the entire tropical set locally. -/
theorem regular_flat_over {W : Set (Point (d+2))} (hc : ClosedG W) (hir : Irred W)
    (s : Fin d ↪ Fin (d+2)) (hs : Dominant W (fun z i => z.2 (s i))) (hi : ¬ AtLeast W Prod.snd (d+1)) :
    ∃ A : Rows 2 (d+2), Indep A ∧ (RegularFlat W A).Nonempty ∧
      Function.Surjective (fun x : (realRows A).ker => coordinateProjection s x.val) := by
  classical
  obtain ⟨M,hM⟩ := finite_tropical_sections hc hir hi s hs
  obtain ⟨B,hind,hcover⟩ := tropical_flat_cover hi
  let π := coordinateProjection s
  let H (A : ↥B) := (realRows A.val).ker
  have dim (A : ↥B) : finrank ℝ (H A) = d := ker_dimension A.val (hind _ A.2)
  let pair := ↥M × ↥B
  let S (p : pair) := {u : Fin d → ℝ |
    p.1.val u ∈ Trop W ∧ π (p.1.val u) = u ∧ p.1.val u ∈ H p.2}
  have cls (p : pair) : IsClosed (S p) := by
    have cont := p.1.val.toContinuousLinearMap.continuous
    exact ((closed_trop W).preimage cont).inter
      ((isClosed_eq (π.toContinuousLinearMap.continuous.comp cont) continuous_id).inter
        ((H p.2).closed_of_finiteDimensional.preimage cont))
  have cv : (⋃ p : pair, S p) = univ := eq_univ_of_forall fun v => by
    obtain ⟨L,hL,ht,he⟩ := hM v
    obtain ⟨A,hA,hk⟩ := hcover _ ht
    exact mem_iUnion.mpr ⟨(⟨L,hL⟩,⟨A,hA⟩),ht,he,
      funext fun j => (realRows_coord A _ j).trans (hk j)⟩
  obtain ⟨p,hn⟩ := nonempty_interior_of_iUnion_of_closed cls cv
  let U := interior (S p)
  let L := p.1.val
  let A := p.2
  have hU (u) (hu : u ∈ U) : L u ∈ Trop W ∧ π (L u) = u ∧ L u ∈ H A := (show u ∈ S p from interior_subset (s := S p) hu)
  have right (x : Fin d → ℝ) : π (L x) = x := by
    let R := π.comp L - LinearMap.id
    have htop : R.ker = ⊤ := whole_of_open hn isOpen_interior R.ker (fun u hu =>
      show π (L u) - u = 0 from sub_eq_zero.mpr (hU u hu).2.1)
    exact sub_eq_zero.mp (show x ∈ R.ker from htop ▸ Submodule.mem_top)
  have inj : Function.Injective L := Function.LeftInverse.injective right
  have contains : L.range ≤ H A := by
    have ht : (H A).comap L = ⊤ := whole_of_open hn isOpen_interior _ (fun u hu => (hU u hu).2.2)
    rintro _ ⟨u,rfl⟩
    exact (show u ∈ (H A).comap L from ht ▸ Submodule.mem_top)
  have eql : L.range = H A := Submodule.eq_of_le_of_finrank_eq contains (by
    rw [LinearMap.finrank_range_of_inj inj,dim]; simp)
  let Bad := {b : ↥B // ¬ H A ≤ H b}
  let domain (b : Bad) := (H b.val).comap L
  have proper (b : Bad) : domain b ≠ ⊤ := by
    intro eq
    apply b.2
    intro z hz
    have hh : z ∈ L.range := eql ▸ hz
    obtain ⟨u,rfl⟩ := hh
    exact (show u ∈ domain b from eq ▸ Submodule.mem_top)
  have dense : Dense (⋂ b : Bad, ((domain b : Set (Fin d → ℝ))ᶜ)) :=
    dense_iInter_of_isOpen (fun b => (domain b).closed_of_finiteDimensional.isOpen_compl)
      (fun b => dense_compl_space _ (proper b))
  obtain ⟨u,hu,hbad⟩ := dense.inter_open_nonempty U isOpen_interior hn
  let w := L u
  have wt : w ∈ Trop W := (hU u hu).1
  have avoid (b : Bad) : w ∉ H b.val := mem_iInter.mp hbad b
  have nb (b : Bad) : ∀ᶠ z in 𝓝 w, z ∉ H b.val :=
    (H b.val).closed_of_finiteDimensional.isOpen_compl.mem_nhds (avoid b)
  have ct : Continuous π := π.toContinuousLinearMap.continuous
  have nU : ∀ᶠ z in 𝓝 w, π z ∈ U :=
    ct.continuousAt.eventually (isOpen_interior.mem_nhds ((right u).symm ▸ hu))
  refine ⟨A.val,hind _ A.2,⟨w,wt,?_⟩,fun v => ⟨⟨L v,contains ⟨v,rfl⟩⟩,right v⟩⟩
  filter_upwards [eventually_all.mpr nb,nU] with z nz nu
  constructor
  · intro ht
    obtain ⟨C,hC,hz⟩ := hcover z ht
    let b : ↥B := ⟨C,hC⟩
    have el : z ∈ H b := funext fun j => (realRows_coord C _ j).trans (hz j)
    have le : H A ≤ H b := by by_contra h; exact nz ⟨b,h⟩ el
    have eq := Submodule.eq_of_le_of_finrank_eq le ((dim A).trans (dim b).symm)
    have he : realRows A.val z = 0 := (show z ∈ H A from eq ▸ el)
    exact fun j => (realRows_coord A.val z j).symm.trans (congrFun he j)
  · intro h
    have hH : z ∈ H A := funext fun j => (realRows_coord A.val z j).trans (h j)
    obtain ⟨x,rfl⟩ := (show z ∈ L.range from eql ▸ hH)
    exact (hU x ((right x) ▸ nu)).1

theorem regular_flat_exists {W : Set (Point (d+2))} (hc : ClosedG W) (hir : Irred W)
    (lo : AtLeast W Prod.snd d) (hi : ¬ AtLeast W Prod.snd (d+1)) :
    ∃ A : Rows 2 (d+2), Indep A ∧ (RegularFlat W A).Nonempty := by
  obtain ⟨s,hs⟩ := lo
  obtain ⟨A,i,h,-⟩ := regular_flat_over hc hir s hs hi
  exact ⟨A,i,h⟩

end EAC.ResultI.StrictCone
end
