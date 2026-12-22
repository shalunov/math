module
public import CharbonnelBaire14
public import CharbonnelLimit14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
variable {X:Type} [TopologicalSpace X] [BaireSpace X]
def Quiet {Y:Type} [TopologicalSpace Y] (A:Set Y) :=
  ∀U:Set Y, IsOpen U → U ⊆ closure A → U ⊆ closure (interior A)
def shadowBand (A:Set (X×ℝ)) (b:RatBand):Set X:={x|∃t∈band b,(x,t)∈A}
omit [BaireSpace X] in
theorem dense_rectangle {A:Set (X×ℝ)} {U:Set X} {J:Set ℝ}
    (inc:U×ˢJ⊆closure A) (b:RatBand) (bJ:band b⊆J) : U⊆closure (shadowBand A b) := by
  intro x hx;obtain ⟨t,ht⟩:=band_ne b
  apply _root_.mem_closure_iff.mpr;intro O o hx'
  obtain ⟨⟨y,v⟩,⟨hy,hv⟩,hA⟩:=(_root_.mem_closure_iff (x:=(x,t))).mp (inc ⟨hx,bJ ht⟩) (O×ˢband b) (o.prod isOpen_Ioo) ⟨hx',ht⟩
  exact ⟨y,hy,v,hv,hA⟩

theorem thin_closure_step {A:Set (X×ℝ)} {C:ℕ→Set (X×ℝ)} (cl:∀i,IsClosed (C i)) (eq:A=⋃i,C i)
    (caps:∀x,∃K,PieceCover K (fieldSlice A x)) (sh:∀b,Quiet (shadowBand A b)) (thin:interior A=∅) :
    interior (closure A)=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr;rintro ⟨x,t⟩ ht
  obtain ⟨U,J,uo,jo,hU,hJ,h⟩:=isOpen_prod_iff.mp isOpen_interior x t ht
  have inc:U×ˢJ⊆closure A:=h.trans interior_subset
  have gx (b:RatBand):∀ᶠ x in residual X,band b⊆J→x∈U→x∈shadowBand A b := by
    by_cases bj:band b⊆J
    · exact (residual_membership (sh b U uo (dense_rectangle inc b bj))).mono (fun x hx _=>hx)
    exact Eventually.of_forall (fun _ hb=>(bj hb).elim)
  have good:= (eventually_countable_forall.mpr gx).and (Fsigma_fibres cl eq thin)
  obtain ⟨y,hy,hb,hthin⟩:=(dense_of_mem_residual good).inter_open_nonempty U uo ⟨x,hU⟩
  obtain ⟨K,cap⟩:=caps y
  have fin:=sparse_finite cap hthin
  obtain ⟨b₀,bJ⟩:=band_in jo ⟨t,hJ⟩
  have ni:¬ J⊆fieldSlice A y:=fun sub=>Ioo_infinite (by exact_mod_cast b₀.prop : (b₀.val.1:ℝ)<b₀.val.2) (fin.subset (bJ.trans sub))
  obtain ⟨v,hv,hv'⟩:=Set.not_subset.mp ni
  obtain ⟨b,b'⟩:=band_in (jo.sdiff fin.isClosed) ⟨v,hv,hv'⟩
  obtain ⟨w,hw,hA⟩:=hb b (b'.trans sdiff_subset) hy
  exact (b' hw).2 hA

theorem thin_zero_section {A:Set (X×ℝ)} {C:ℕ→Set (X×ℝ)} (cl:∀i,IsClosed (C i)) (eq:A=⋃i,C i)
    (caps:∀x,∃K,PieceCover K (fieldSlice A x)) (pos:∀z∈A,0<z.2)
    (sh:∀r:ℝ,0<r→Quiet {x|∃t∈Ioo (0:ℝ) r,(x,t)∈A}) (thin:interior A=∅) :
    interior {x:X|(x,0)∈closure A}=∅ := by
  classical
  let U:=interior {x:X|(x,0)∈closure A}
  have gx (n:ℕ):∀ᶠ x in residual X,x∈U→∃t∈Ioo (0:ℝ) (Many14.tubeRadius n),(x,t)∈A := by
    have pr:=Many14.radius_pos n
    apply residual_membership
    apply sh _ pr U isOpen_interior
    intro x hx;apply _root_.mem_closure_iff.mpr;intro O o ox
    have hit:(x,(0:ℝ))∈closure A:=show x∈{v:X | (v,0)∈closure A} from interior_subset hx
    obtain ⟨⟨y,v⟩,⟨hy,_,hi⟩,hA⟩:=(_root_.mem_closure_iff (x:=(x,(0:ℝ)))).mp hit (O×ˢIoo (-(Many14.tubeRadius n)) (Many14.tubeRadius n)) (o.prod isOpen_Ioo) ⟨ox,neg_lt_zero.mpr pr,pr⟩
    exact ⟨y,hy,v,⟨pos _ hA,hi⟩,hA⟩
  apply eq_empty_iff_forall_notMem.mpr;intro w hw
  have good:=(eventually_countable_forall.mpr gx).and (Fsigma_fibres cl eq thin)
  obtain ⟨x,hx,all,th⟩:=(dense_of_mem_residual good).inter_open_nonempty U isOpen_interior ⟨w,hw⟩
  obtain ⟨K,cap⟩:=caps x
  have cf: IsClosed (fieldSlice A x):=(sparse_finite cap th).isClosed
  have hit:0∈closure (fieldSlice A x):= by
    apply Metric.mem_closure_iff.mpr
    intro e pe;obtain ⟨n,hn⟩:=exists_nat_one_div_lt pe
    obtain ⟨v,⟨pv,hi⟩,hA⟩:=all n hx
    refine ⟨v,hA,?_⟩;simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_pos pv] using hi.trans hn
  rw [cf.closure_eq] at hit
  exact (lt_irrefl (0:ℝ)) (pos (x,0) hit)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
