module
public import PfaffThinTube14
public import ManyExistential14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {X Y Q P ι:Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {d K:ℕ} {l:Filter ι}

theorem hausdorff_of_approaches {F:ι→Set X} {Z:Set X} (cp:IsCompact Z) (lim:Approaches l F Z) :
    Tendsto (fun i=>hausdorffEDist (F i) Z) l (𝓝 0) := by
  classical
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε pe
  by_cases top:ε=⊤
  · subst ε;exact Eventually.of_forall (fun _=>le_top)
  let E:=ε.toReal
  have ep:0<E:=ENNReal.toReal_pos pe.ne' top
  have ch:ENNReal.ofReal E=ε:=ENNReal.ofReal_toReal top
  have hp:0<E/2:=half_pos ep
  obtain ⟨T,sub,finite,cover⟩:=cp.finite_cover_balls hp
  let _ : Fintype T:=finite.fintype
  have hits (z:T):∀ᶠ i in l,(F i∩ball z.val (E/2)).Nonempty :=
    lim.2 _ isOpen_ball ⟨_,sub z.prop,mem_ball_self hp⟩
  filter_upwards [lim.1 _ isOpen_thickening (self_subset_thickening ep Z),eventually_all.mpr hits] with i inc hit
  apply hausdorffEDist_le_of_mem_edist
  · intro x hx;obtain ⟨z,hz,near⟩:=(mem_thickening_iff_exists_edist_lt Z x).mp (inc hx)
    exact ⟨z,hz,ch ▸ near.le⟩
  · intro z hz
    obtain ⟨w,hw,near⟩:=mem_iUnion₂.mp (cover hz)
    obtain ⟨u,hu,uw⟩:=hit ⟨w,hw⟩
    have close:dist z u<E:=(dist_triangle_right z u w).trans_lt ((add_lt_add near uw).trans_eq (add_halves E))
    exact ⟨u,hu,by rw [edist_dist,←ch];exact ENNReal.ofReal_le_ofReal close.le⟩

theorem hausdorff_image {F:ι→Set X} {Z:Set X} (cp:IsCompact Z)
    (lim:Tendsto (fun i=>hausdorffEDist (F i) Z) l (𝓝 0)) {f:X→Y} (hf:Continuous f) :
    Tendsto (fun i=>hausdorffEDist (f '' F i) (f '' Z)) l (𝓝 0) := by
  have H:=approaches_of_hausdorff cp lim
  apply hausdorff_of_approaches (cp.image hf)
  constructor
  · intro U o h
    filter_upwards [H.1 _ (o.preimage hf) (image_subset_iff.mp h)] with i hi
    exact image_subset_iff.mpr hi
  · rintro U o ⟨w,⟨z,hz,rfl⟩,hw⟩
    filter_upwards [H.2 _ (o.preimage hf) ⟨z,hz,hw⟩] with i hi
    obtain ⟨v,hv,ok⟩:=hi;exact ⟨f v,mem_image_of_mem _ hv,ok⟩

/-- The two sequences need not be definable. Only the one fixed family of
approximants carries complexity, so its component budget can be reused. -/
def Obtained (W:Q→Set X) (S:Set X) : Prop :=
  ∃ q:ℕ→ℕ→Q, ∃Z:ℕ→Set X,
    (∀i j,Bornology.IsBounded (W (q i j))) ∧ (∀i,IsCompact (Z i)) ∧
    (∀i,Tendsto (fun j=>hausdorffEDist (W (q i j)) (Z i)) atTop (𝓝 0)) ∧
    Monotone Z ∧ S=⋃i,Z i

theorem Obtained.pieces {W:Q→Set (Space d)} {S:Set (Space d)} (O:Obtained W S)
    (h:∀q,PieceCover K (W q)) : PieceCover K S := by
  rcases O with ⟨q,Z,_,cp,lim,mono,rfl⟩
  exact pieces_directed_union mono.directed_le (fun i=>pieces_hausdorff_limit (cp i) (lim i) (Eventually.of_forall fun j=>h (q i j)))

theorem Obtained.image [ProperSpace X] {W:Q→Set X} {S:Set X} (O:Obtained W S)
    {f:X→Y} (hf:Continuous f) : Obtained (fun q=>f '' W q) (f '' S) := by
  rcases O with ⟨q,Z,b,cp,lim,mono,rfl⟩
  refine ⟨q,fun i=>f '' Z i,fun i j=>?_,fun i=>(cp i).image hf,fun i=>hausdorff_image (cp i) (lim i) hf,
    fun i j h=>image_mono (mono h),image_iUnion⟩
  exact ((b i j).isCompact_closure.image hf).isBounded.subset (image_mono subset_closure)

theorem Obtained.prod {W:Q→Set X} {V:P→Set Y} {S:Set X} {T:Set Y} (O:Obtained W S)
    (U:Obtained V T) : Obtained (fun t:Q×P=>W t.1 ×ˢ V t.2) (S ×ˢ T) := by
  rcases O with ⟨q,Z,b,cp,lim,mono,rfl⟩
  rcases U with ⟨p,H,b',ch,lh,mh,rfl⟩
  refine ⟨fun i j=>(q i j,p i j),fun i=>Z i ×ˢ H i,fun i j=>(b i j).prod (b' i j),fun i=>(cp i).prod (ch i),?_,
    fun i j hij=>Set.prod_mono (mono hij) (mh hij),?_⟩
  · intro i;apply ENNReal.tendsto_nhds_zero.mpr;intro ε pe
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (lim i) ε pe,ENNReal.tendsto_nhds_zero.mp (lh i) ε pe] with j hj hb
    exact hausdorffEDist_prod_le.trans (max_le hj hb)
  ext z;constructor
  · rintro ⟨h,k⟩;obtain ⟨i,hi⟩:=mem_iUnion.mp h;obtain ⟨j,hj⟩:=mem_iUnion.mp k
    exact mem_iUnion.mpr ⟨max i j,mono (le_max_left ..) hi,mh (le_max_right ..) hj⟩
  intro h;obtain ⟨i,hz,hw⟩:=mem_iUnion.mp h
  exact ⟨mem_iUnion.mpr ⟨_,hz⟩,mem_iUnion.mpr ⟨_,hw⟩⟩

theorem Obtained.cut {W:Q→Set X} {S C:Set X} (O:Obtained W S) (cl:IsClosed C) :
    Obtained (fun t:Q×ℝ=>W t.1 ∩ thickening t.2 C) (S∩C) := by
  rcases O with ⟨q,Z,b,cp,lim,mono,rfl⟩
  choose g _ cut using fun i=>tube_subsequence (cp i) (lim i)
  refine ⟨fun i j=>(q i (g i j),tubeRadius j),fun i=>Z i∩C,
    fun i j=>(b i (g i j)).subset inter_subset_left,fun i=>(cp i).inter_right cl,fun i=>cut i C cl,
    fun i j h=>inter_subset_inter_left _ (mono h),?_⟩
  exact iUnion_inter C Z

/-- A diagonal tube in a single fixed base family realizes intersection; the diagonal
itself can contain an entire limit component not present on any original fibre. -/
theorem Obtained.inter [ProperSpace X] [T2Space X] {W:Q→Set X} {V:P→Set X} {S T:Set X}
    (O:Obtained W S) (U:Obtained V T) :
    Obtained (fun t:(Q×P)×ℝ=>Prod.fst '' ((W t.1.1 ×ˢ V t.1.2)∩thickening t.2 (diagonal X))) (S∩T) := by
  have h:=((O.prod U).cut isClosed_diagonal).image continuous_fst
  convert! h using 1
  ext x;constructor
  · rintro ⟨hx,hy⟩;exact ⟨(x,x),⟨⟨hx,hy⟩,rfl⟩,rfl⟩
  rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,eq⟩,rfl⟩
  change u=v at eq;exact ⟨hu,eq ▸ hv⟩

/-- In particular the starting family is the *actual* arbitrary existential
exp/atan execution tape, rather than a conjectured bound on a weak structure. -/
theorem obtained_existential [Fintype Q] {β:Type} {n s:ℕ} {φ:base.BoundedFormula β n}
    (hf:φ.IsQF) (ρ:β→Q⊕Fin s) (σ:Fin n→Q⊕Fin s) (π:Space s→Space d) (hπ:Continuous π) :
    ∃K,∀S,Obtained (fun q=>{u|∃z,φ.Realize (Tape14.env ρ q z) (Tape14.env σ q z) ∧ π z=u}) S→PieceCover K S := by
  obtain ⟨K,h⟩:=Tape14.existential_image hf ρ σ π hπ
  exact ⟨K,fun _ hs=>hs.pieces h⟩

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
