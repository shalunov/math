module
public import PfaffWells14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {d K:ℕ} {ι X : Type} [TopologicalSpace X]

/-- An upward directed exhaustion does not increase a uniform bound on components,
even without local connectivity or closedness of its stages. -/
theorem pieces_directed_union [Nonempty ι] {F:ι→Set X}
    (dir:Directed (· ⊆ ·) F) (h:∀ i,PieceCover K (F i)) : PieceCover K (⋃i,F i) := by
  classical
  apply cover_of_components
  intro s hs
  choose z mem eq using fun C:s=>hs C.val C.property
  choose j hj using fun C:s=>mem_iUnion.mp (mem C)
  obtain ⟨a,inc⟩:=dir.finset_le (Finset.univ.image j)
  apply components_bound (h a) (subset_iUnion F a) s
  intro C hc
  let c:s:=⟨C,hc⟩
  exact ⟨z c,inc _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩) (hj c),eq c⟩

/-- Upper and lower open-set tests for hyperspace convergence.  Empty sets are allowed. -/
def Approaches (l:Filter ι) (F:ι→Set X) (Z:Set X) : Prop :=
  (∀U,IsOpen U→Z⊆U→∀ᶠ i in l,F i⊆U) ∧
  (∀U,IsOpen U→(Z ∩ U).Nonempty→∀ᶠ i in l,(F i ∩ U).Nonempty)

theorem hit_cap {J:Type} [Fintype J] {V:Set X} {W:J→Set X} (h:PieceCover K V)
    (cl:∀j,IsClosed (W j)) (avoid:∀j,∀z∈V,z∈W j→z∈interior (W j))
    (dis:Pairwise (fun i j=>Disjoint (W i) (W j))) (hit:∀j,(V∩W j).Nonempty) :
    Fintype.card J≤K := by
  classical
  obtain ⟨P,hP,allP⟩:=h
  choose z hz hw using hit
  choose c hc using fun i=>mem_iUnion.mp (allP ▸ hz i)
  have inc i:P (c i)⊆interior (W i) := by
    apply (hP (c i)).subset_left_of_subset_union isOpen_interior (cl i).isOpen_compl
      (Set.disjoint_left.mpr (fun _ h1 h2=>h2 (interior_subset h1)))
    · intro x hx
      by_cases xw:x∈W i
      · exact Or.inl (avoid i x (allP.symm ▸ mem_iUnion.mpr ⟨_,hx⟩) xw)
      exact Or.inr xw
    · exact ⟨z i,hc i,avoid i _ (hz i) (hw i)⟩
  have inj:Function.Injective c := by
    intro i j eq;by_contra ne
    exact Set.disjoint_left.mp (dis ne) (interior_subset (inc i (eq.symm ▸ hc j))) (hw j)
  simpa using Fintype.card_le_of_injective c inj

/-- A compact hyperspace limit cannot gain connected components. -/
theorem pieces_of_approaches {l:Filter ι} [l.NeBot] {F:ι→Set (Space d)} {Z:Set (Space d)}
    (cp:IsCompact Z) (conv:Approaches l F Z) (h:∀ᶠ i in l,PieceCover K (F i)) : PieceCover K Z := by
  classical
  apply cover_of_components
  intro s hs
  choose z mem eq using fun j:s=>hs j.val j.prop
  let loc (j:s):Z:=⟨z j,mem j⟩
  have inj:Function.Injective (fun j=>ConnectedComponents.mk (loc j)) := by
    intro i j e
    apply Subtype.ext
    rw [eq i,eq j,connectedComponentIn_eq_image (mem i),connectedComponentIn_eq_image (mem j)]
    exact congrArg (fun C:Set Z=>Subtype.val '' C) (ConnectedComponents.coe_eq_coe.mp e)
  obtain ⟨W,props,apart⟩:=Lift14.separate_wells cp loc inj
  have av (j:s):∀ᶠ i in l,∀v∈F i,v∈W j→v∈interior (W j) := by
    have op : IsOpen (W j \ interior (W j))ᶜ :=((props j).1.diff isOpen_interior).isClosed.isOpen_compl
    have sub:Z⊆(W j \ interior (W j))ᶜ := fun v hv front=>(props j).2.2 _ front hv
    filter_upwards [conv.1 _ op sub] with i hi v hv hw
    by_contra nv;exact hi hv ⟨hw,nv⟩
  have meet (j:s):∀ᶠ i in l,(F i∩W j).Nonempty := by
    have inn:(loc j).val∈interior (W j) := by
      by_contra hn;exact (props j).2.2 _ ⟨(props j).2.1,hn⟩ (loc j).prop
    filter_upwards [conv.2 _ isOpen_interior ⟨(loc j).val,(loc j).prop,inn⟩] with i hi
    exact hi.mono (inter_subset_inter_right _ interior_subset)
  obtain ⟨i,good,allA,allM⟩:=(h.and ((eventually_all.mpr av).and (eventually_all.mpr meet))).exists
  simpa using hit_cap good (fun j=>(props j).1.isClosed) allA apart allM

/-- Cantor intersection, with no connectedness hypotheses on the approximants. -/
theorem pieces_compact_inter {F:ℕ→Set (Space d)} (anti:Antitone F)
    (cp:∀i,IsCompact (F i)) (h:∀i,PieceCover K (F i)) : PieceCover K (⋂i,F i) := by
  have cl:=isClosed_iInter (fun i=>(cp i).isClosed)
  apply pieces_of_approaches (l:=atTop) ((cp 0).of_isClosed_subset cl (iInter_subset _ 0)) _ (Eventually.of_forall h)
  constructor
  · intro U op sub
    have ex:∃i,F i⊆U := by
      by_contra! contra
      have meet (i:ℕ):(F i \ U).Nonempty := by
        obtain ⟨z,hz,hn⟩:=Set.not_subset.mp (contra i)
        exact ⟨z,hz,hn⟩
      obtain ⟨z,hz⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i=>F i \ U)
        (fun i=>sdiff_subset_sdiff_left (anti (Nat.le_succ i))) meet ((cp 0).diff op) (fun i=>((cp i).diff op).isClosed)
      exact ((mem_iInter.mp hz 0).2) (sub (mem_iInter.mpr (fun i=>(mem_iInter.mp hz i).1)))
    obtain ⟨i,hi⟩:=ex
    exact (eventually_ge_atTop i).mono (fun j hj=>(anti hj).trans hi)
  · rintro U _ ⟨z,hz,hu⟩
    exact Eventually.of_forall (fun i=>⟨z,mem_iInter.mp hz i,hu⟩)

/-- The actual extended Hausdorff metric supplies the two open-set convergence
tests. Neither the approximants nor the limit need be nonempty. -/
theorem approaches_of_hausdorff {Y:Type} [PseudoMetricSpace Y] {l:Filter ι} {F:ι→Set Y} {Z:Set Y} (cp:IsCompact Z)
    (dist:Tendsto (fun i=>hausdorffEDist (F i) Z) l (𝓝 0)) : Approaches l F Z := by
  constructor
  · intro U op sub
    obtain ⟨r,pr,small⟩:=cp.exists_thickening_subset_open op sub
    filter_upwards [dist.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr pr))] with i hi x hx
    exact small ((mem_thickening_iff_exists_edist_lt Z x).mpr (exists_edist_lt_of_hausdorffEDist_lt hx hi))
  · rintro U op ⟨z,hz,hu⟩
    obtain ⟨r,pr,small⟩:=isCompact_singleton.exists_thickening_subset_open op (singleton_subset_iff.mpr hu)
    filter_upwards [dist.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr pr))] with i hi
    obtain ⟨x,hx,near⟩:=exists_edist_lt_of_hausdorffEDist_lt hz (by rwa [hausdorffEDist_comm])
    exact ⟨x,hx,small ((mem_thickening_iff_exists_edist_lt {z} x).mpr ⟨z,rfl,(edist_comm x z) ▸ near⟩)⟩

theorem pieces_hausdorff_limit {l:Filter ι} [l.NeBot] {F:ι→Set (Space d)} {Z:Set (Space d)}
    (cp:IsCompact Z) (dist:Tendsto (fun i=>hausdorffEDist (F i) Z) l (𝓝 0))
    (h:∀ᶠ i in l,PieceCover K (F i)) : PieceCover K Z :=
  pieces_of_approaches cp (approaches_of_hausdorff cp dist) h

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
