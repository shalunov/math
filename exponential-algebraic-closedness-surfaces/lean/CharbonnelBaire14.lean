module
public import CharbonnelGrammar14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
variable {X:Type} [TopologicalSpace X]
abbrev RatBand:= {p:ℚ×ℚ // p.1<p.2}
def band (p:RatBand) : Set ℝ := Ioo (p.val.1:ℝ) (p.val.2:ℝ)
theorem band_ne (p:RatBand):(band p).Nonempty:=nonempty_Ioo.mpr (by exact_mod_cast p.prop)
theorem band_in {U:Set ℝ} (o:IsOpen U) (hn:U.Nonempty) : ∃b:RatBand,band b⊆U := by
  obtain ⟨a,c,hac,H⟩:=o.exists_Ioo_subset hn
  obtain ⟨p,ap,pc⟩:=exists_rat_btwn hac
  obtain ⟨q,pq,qc⟩:=exists_rat_btwn pc
  refine ⟨⟨⟨p,q⟩,by exact_mod_cast pq⟩,fun _ ht=>H ⟨ap.trans ht.1,ht.2.trans qc⟩⟩

def fieldSlice (A:Set (X×ℝ)) (x:X):Set ℝ:={t|(x,t)∈A}
def holdsBand (C:Set (X×ℝ)) (b:RatBand):Set X:={x|band b ⊆ fieldSlice C x}
theorem holds_closed {C:Set (X×ℝ)} (h:IsClosed C) (b:RatBand):IsClosed (holdsBand C b):=by
  have e:holdsBand C b=⋂t:band b,(fun x:X=>(x,t.val)) ⁻¹' C:=by
    ext x;constructor
    · exact fun hx=>mem_iInter.mpr (fun t=>hx t.prop)
    intro hx t ht;exact mem_iInter.mp hx ⟨t,ht⟩
  rw [e];exact isClosed_iInter fun t=>h.preimage (continuous_id.prodMk continuous_const)
theorem band_nowhere {C:Set (X×ℝ)} (h:IsClosed C) (thin:interior C=∅) (b:RatBand) :
    IsNowhereDense (holdsBand C b) := by
  apply (holds_closed h b).isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨t,ht⟩:=band_ne b
  have inc:interior (holdsBand C b) ×ˢ band b ⊆ C:=fun w hw=>interior_subset hw.1 hw.2
  have red:=interior_maximal inc (isOpen_interior.prod isOpen_Ioo) (show (x,t)∈interior (holdsBand C b) ×ˢ band b from ⟨hx,ht⟩)
  rw [thin] at red;exact red
theorem Fsigma_fibres {A:Set (X×ℝ)} {C:ℕ→Set (X×ℝ)} (closed:∀i,IsClosed (C i))
    (eq:A=⋃i,C i) (thin:interior A=∅) :
    ∀ᶠ x in residual X,interior (fieldSlice A x)=∅ := by
  have ci (i):interior (C i)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr;intro y hy
    have bad:=interior_mono (eq ▸ subset_iUnion C i) hy;rw [thin] at bad;exact bad
  have good (i:ℕ) (b:RatBand):∀ᶠ x in residual X,x∉holdsBand (C i) b :=
    (band_nowhere (closed i) (ci i) b).isMeagre
  have all:∀ᶠ x in residual X,∀i b,x∉holdsBand (C i) b :=
    eventually_countable_forall.mpr (fun i=>eventually_countable_forall.mpr (good i))
  filter_upwards [all] with x hx
  have ce (i):IsClosed (fieldSlice (C i) x):=(closed i).preimage (continuous_const.prodMk continuous_id)
  have noe (i):interior (fieldSlice (C i) x)=∅:=by
    by_contra! h
    obtain ⟨b,inc⟩:=band_in isOpen_interior h
    exact hx i b (inc.trans interior_subset)
  have eq':fieldSlice A x=⋃i,fieldSlice (C i) x:=by ext t;simp [fieldSlice,eq]
  rw [eq'];exact interior_iUnion_eq_empty_of_isClosed_nat ce (fun i=>(ce i).isNowhereDense_iff.mpr (noe i))

theorem sparse_finite {A:Set ℝ} {K:ℕ} (h:PieceCover K A) (thin:interior A=∅) : A.Finite := by
  obtain ⟨C,hc,eq⟩:=h
  rw [eq];apply finite_iUnion;intro i
  apply Set.Subsingleton.finite
  have not_lt (u v:ℝ) (hu:u∈C i) (hv:v∈C i):¬u<v:=by
    intro lt
    have inc:Ioo u v⊆A:=(Ioo_subset_Icc_self.trans ((hc i).ordConnected.out hu hv)).trans (eq ▸ subset_iUnion C i)
    obtain ⟨t,ht⟩:=nonempty_Ioo.mpr lt
    have bad:=interior_maximal inc isOpen_Ioo ht;rw [thin] at bad;exact bad
  exact fun u hu v hv=>le_antisymm (le_of_not_gt (not_lt v u hv hu)) (le_of_not_gt (not_lt u v hu hv))

/-- A relative residual substitute for taking complements inside the positive
class. Only the genuine open dense part is used. -/
theorem residual_membership {U A:Set X} (h:U ⊆ closure (interior A)) :
    ∀ᶠ x in residual X,x∈U→x∈A := by
  let D:=interior A ∪ (closure (interior A))ᶜ
  have dense:Dense D:=by
    rw [dense_iff_closure_eq,closure_union];apply eq_univ_of_forall;intro x
    by_cases hx:x∈closure (interior A)
    · exact .inl hx
    exact .inr (subset_closure hx)
  filter_upwards [show ∀ᶠ x in residual X,x∈D from residual_of_dense_open (isOpen_interior.union isClosed_closure.isOpen_compl) dense] with x hx hxU
  rcases hx with hx|hx
  · exact interior_subset hx
  exact (hx (h hxU)).elim
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
