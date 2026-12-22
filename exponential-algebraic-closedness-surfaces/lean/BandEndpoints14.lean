module
public import ThomBands14
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo Uniform.Capture14
variable {S I : Type} {n : ℕ}
def anchors (L : Finset (Equation I n)) (q : I→ℝ) (v : Space n) : Finset ℝ :=
  insert (-1) (insert 1 ((L.biUnion fun p=>(sp p q v).roots.toFinset).filter fun y=>|y|≤1))
theorem anchor_branch {L : Finset (Equation I n)} {q : I→ℝ} {v : Space n} {y:ℝ}
    (h : y∈anchors L q v) : ∃j:BandBranch L,BranchRow j q v y := by
  classical
  simp only [anchors,Finset.mem_insert,Finset.mem_filter,Finset.mem_biUnion,Multiset.mem_toFinset,mem_roots'] at h
  rcases h with rfl|rfl|⟨⟨p,hp,hn,hr⟩,hy⟩
  · exact ⟨.inl false,rfl⟩
  · exact ⟨.inl true,rfl⟩
  exact ⟨.inr ⟨⟨p,hp⟩,fun k=>sgn3 (jetVal p k q (v,y))⟩,hy,mem_univ _,hn,hr,fun _=>rfl⟩
theorem gap_sign {f : ℝ→ℝ} (hf : Continuous f) {a d s t : ℝ} (hs : s∈Ioo a d) (ht : t∈Ioo a d)
    (zero : ∀v∈Ioo a d,f v≠0) : 0<f s ↔ 0<f t := by
  let P := {s|0<f s};let N := {s|f s<0}
  have dis : Disjoint P N := disjoint_left.mpr fun {v} hp hn=> (show 0 < f v from hp).not_gt (show f v < 0 from hn)
  have cov : Ioo a d ⊆ P∪N := fun v hv=> (zero v hv).symm.lt_or_gt
  rcases isPreconnected_Ioo.subset_or_subset (isOpen_lt continuous_const hf) (isOpen_lt hf continuous_const) dis cov with pp|nn
  · exact iff_of_true (pp hs) (pp ht)
  exact iff_of_false (nn hs).not_gt (nn ht).not_gt

/-- All signs throughout each entire root-free interval are constant. Both
endpoints are selected from fixed Thom descriptors or the box sentinels.
Root points are included using the same endpoint twice. -/
theorem exact_sweeps {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    ∃L : Finset (Equation I n),∀q (v:ℝ→Space n) y, |y|≤1 → y∈shadow F q v →
      ∃j k:BandBranch L,y∈swept F j k q v := by
  classical
  obtain ⟨L,hL⟩ := sign_list (eliminate (projection tarski_query) hf _ id sign_inputs)
  refine ⟨L,fun q v y hy hit=>?_⟩
  obtain ⟨t,ht⟩ := hit
  let w := v t
  let R := anchors L q w
  have left:(-1:ℝ)∈R := by simp [R,anchors]
  have right:(1:ℝ)∈R := by simp [R,anchors]
  by_cases mem:y∈R
  · obtain ⟨j,hj⟩ := anchor_branch mem
    refine ⟨j,j,t,⟨y,y,hj,hj,fun s _=>?_⟩,1/2,by norm_num [unit],?_⟩
    · convert ht using 2 <;> ring
    change y=(1-1/2)*bfun j q w+(1/2)*bfun j q w
    rw [bfun_eq _ hj];ring
  have hneg : -1 < y := (abs_le.mp hy).1.lt_of_ne (fun e=>mem (e ▸ left))
  have hpos : y < 1 := (abs_le.mp hy).2.lt_of_ne (fun e=>mem (e.symm ▸ right))
  obtain ⟨l,⟨hl,hly⟩,hm⟩ := ((R.finite_toSet.inter_of_left (Iio y)).isCompact).exists_isGreatest ⟨-1,left,hneg⟩
  obtain ⟨d,⟨hd,hyd⟩,hn⟩ := ((R.finite_toSet.inter_of_left (Ioi y)).isCompact).exists_isLeast ⟨1,right,hpos⟩
  have yl : y∈Ioo l d := ⟨hly,hyd⟩
  have lo : -1≤l := hm ⟨left,hneg⟩
  have up : d≤1 := hn ⟨right,hpos⟩
  have free {s} (hs:s∈Ioo l d) : s∉R := by
    intro hr
    rcases lt_trichotomy s y with lt|rfl|gt
    · exact hs.1.not_ge (hm ⟨hr,lt⟩)
    · exact mem hr
    exact hs.2.not_ge (hn ⟨hr,gt⟩)
  have all {s} (hs:s∈Ioo l d) : Local.put s w∈F q := by
    apply (hL (q,Local.put s w) (q,Local.put y w) ?_).mpr ht
    intro p hp
    let pol := sp p q w
    change 0<pol.eval s ↔ 0<pol.eval y
    by_cases nz:pol=0
    · simp [nz]
    apply gap_sign pol.continuous hs yl
    intro z hz ez
    apply free hz
    simp only [R,anchors,Finset.mem_insert,Finset.mem_filter,Finset.mem_biUnion,Multiset.mem_toFinset,mem_roots']
    exact Or.inr (Or.inr ⟨⟨p,hp,nz,ez⟩,abs_le.mpr ⟨lo.trans hz.1.le,hz.2.le.trans up⟩⟩)
  obtain ⟨j,hj⟩ := anchor_branch hl
  obtain ⟨k,hk⟩ := anchor_branch hd
  have ld : l<d := yl.1.trans yl.2
  have rel (s : ℝ) (hs:unit s) : (1-s)*l+s*d∈Ioo l d := by
    constructor
    · nlinarith [mul_pos hs.1 (sub_pos.mpr ld)]
    nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr ld)]
  refine ⟨j,k,t,⟨l,d,hj,hk,fun s hs=>all (rel s hs)⟩,(y-l)/(d-l),
    ⟨div_pos (sub_pos.mpr yl.1) (sub_pos.mpr ld),(div_lt_one (sub_pos.mpr ld)).mpr (by linarith [yl.2])⟩,?_⟩
  change y=(1-(y-l)/(d-l))*bfun j q w+((y-l)/(d-l))*bfun k q w
  rw [bfun_eq _ hj,bfun_eq _ hk]
  field_simp [sub_ne_zero.mpr ld.ne'];ring

end EAC.ResultI.Count.HP.Local.Real14.Pfaff
