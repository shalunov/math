module
public import ThresholdSamples14
public import PfaffRawRegular14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
variable {n:ℕ}
theorem size_nondegenerate {f:Space n→Space n} (hf:ContDiff ℝ 1 f) (v:Space n) {K}
    (cover : PieceCover K {z|f z=v}) : Size (fun z=>f z=v ∧ (fderiv ℝ f z).det≠0) K := by
  classical
  obtain ⟨A,pc,un⟩:=cover
  have all i : A i⊆{z|f z=v} := un ▸ subset_iUnion A i
  have alone {z i} (hz:z∈A i) (nd:(fderiv ℝ f z).det≠0) : A i⊆{z} := by
    let L:=fderiv ℝ f z
    have unit : IsUnit L.toLinearMap.det := isUnit_iff_ne_zero.mpr nd
    let e := (LinearMap.equivOfIsUnitDet unit).toContinuousLinearEquiv
    have he : (e : Space n→L[ℝ] Space n)=L := by
      apply ContinuousLinearMap.ext;intro w
      exact LinearMap.equivOfIsUnitDet_apply unit w
    have hd : HasStrictFDerivAt f (e : Space n→L[ℝ] Space n) z := he ▸ hf.contDiffAt.hasStrictFDerivAt one_ne_zero
    let g:=hd.toOpenPartialHomeomorph f
    have mem : z∈g.source := hd.mem_toOpenPartialHomeomorph_source
    have cov : A i⊆g.source∪{z}ᶜ := fun w _=>by by_cases eq:w=z;exact Or.inl (eq ▸ mem);exact Or.inr eq
    let V := g.source∩{w|f w=v} 
    have hit {w} (ha:w∈A i) (inG:w∈g.source) : w=z := g.injOn inG mem ((all i ha).trans (all i hz).symm)
    have ne : A i ⊆ {z} ∨ A i ⊆ {z}ᶜ := by
      have cl : IsClosed (((Subtype.val : ↥(A i) → Space n) ⁻¹' {z})) := isClosed_singleton.preimage continuous_subtype_val
      have op : IsOpen (((Subtype.val : ↥(A i) → Space n) ⁻¹' {z})) := by
        have eq : ((Subtype.val : ↥(A i) → Space n) ⁻¹' {z}) = Subtype.val ⁻¹' g.source := by
          ext w
          exact ⟨fun h=> (show w.val∈g.source by rw [show w.val=z from h];exact mem),fun h=>hit w.property h⟩
        rw [eq];exact g.open_source.preimage continuous_subtype_val
      letI : PreconnectedSpace (↥(A i)) := isPreconnected_iff_preconnectedSpace.mp (pc i)
      have t := (show IsClopen (((Subtype.val : ↥(A i) → Space n) ⁻¹' {z})) from ⟨cl,op⟩).eq_univ (show (((Subtype.val : ↥(A i) → Space n) ⁻¹' {z}) : Set ↥(A i)).Nonempty from ⟨⟨z,hz⟩,rfl⟩)
      left;intro w hw;change (⟨w,hw⟩:↥(A i))∈((Subtype.val : ↥(A i) → Space n) ⁻¹' {z});rw [t];trivial
    rcases ne with h|h
    · exact h
    exact False.elim (h hz rfl)
  have B := Size.cover (m:=1) (fun i z=>z∈A i ∧ (fderiv ℝ f z).det≠0)
    (P:=fun z=>f z=v∧(fderiv ℝ f z).det≠0) (by
      rintro z ⟨h,nd⟩
      obtain ⟨i,hi⟩:=mem_iUnion.mp (un ▸ (show z∈{u|f u=v} from h));exact ⟨i,hi,nd⟩)
    (fun i=>Size.singleton (by rintro z w ⟨hz,nd⟩ ⟨hw,_⟩;exact (alone hz nd hw).symm))
  simpa using B
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
