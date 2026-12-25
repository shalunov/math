import IUGregoryActualKuratowskiUlamSections
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

universe u

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

abbrev HostCantor := ℕ→Bool

/-- Prune the countable-image basic opens. On the resulting nonempty
closed core every fiber of the continuous reader is nowhere dense.
No perfect lift or choice of Borel representatives is required. -/
theorem continuous_uncountable_read_closed_core {X : Type u} [TopologicalSpace X]
    [PolishSpace X] (f : X→HostCantor) (cf : Continuous f) (unc : ¬(range f).Countable) :
    ∃ C : Set X,IsClosed C ∧ C.Nonempty ∧
      ∀ r : HostCantor,IsNowhereDense {z : C | f z.val=r} := by
  obtain ⟨B,cB,_,basis⟩:=exists_countable_basis X
  let I := {U : B // (f '' U.val).Countable}
  let _ : Countable B := cB.to_subtype
  let N : Set X := ⋃ U : I,U.val.val
  have oN : IsOpen N := isOpen_iUnion fun U : I=>basis.isOpen U.val.2
  have cN : (f '' N).Countable := by
    change (f '' (⋃ U : I,U.val.val)).Countable
    rw [image_iUnion]
    exact countable_iUnion (fun U : I=>U.2)
  let C := Nᶜ
  have cC : IsClosed C := oN.isClosed_compl
  have nC : C.Nonempty := by
    by_contra h
    have e : N=univ := by
      apply eq_univ_of_forall
      intro x
      by_contra hn
      exact h ⟨x,hn⟩
    apply unc
    simpa only [e,image_univ] using cN
  refine ⟨C,cC,nC,fun r=>?_⟩
  let F : Set C := {x | f x.val=r}
  have cl : IsClosed F := isClosed_singleton.preimage (cf.comp continuous_subtype_val)
  change interior (closure F)=∅
  rw [cl.closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨U,oU,hU⟩:=isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior F))
  have xU : x.val∈U := by change x∈Subtype.val⁻¹' U; rw [hU]; exact hx
  have small : (f '' U).Countable := by
    apply ((countable_singleton r).union cN).mono
    rintro _ ⟨y,hy,rfl⟩
    by_cases p : y∈N
    · exact Or.inr ⟨y,p,rfl⟩
    · apply Or.inl
      let z : C := ⟨y,p⟩
      have hz : z∈interior F := by rw [←hU]; exact hy
      exact (show z∈F from interior_subset hz)
  obtain ⟨W,WB,hxW,sub⟩:=basis.exists_subset_of_mem_open xU oU
  have hW : (f '' W).Countable := small.mono (image_mono sub)
  exact x.2 (mem_iUnion.mpr ⟨⟨⟨W,WB⟩,hW⟩,hxW⟩)

theorem continuous_stock_rosters_uncountable_incomparable {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (G : X→(ℕ→HostCantor)) (mG : Measurable G)
    (f : X→HostCantor) (cf : Continuous f)
    (unc : ¬(range f).Countable) :
    ∃ x y,f x∉range (G y) ∧ f y∉range (G x) := by
  obtain ⟨C,cl,nC,hn⟩:=continuous_uncountable_read_closed_core f cf unc
  let _ : Nonempty C := nC.to_subtype
  let _ : PolishSpace C := cl.polishSpace
  let fc : C→HostCantor := f∘Subtype.val
  let gc : C→(ℕ→HostCantor) := G∘Subtype.val
  have mfc : Measurable fc := (cf.comp continuous_subtype_val).measurable
  have mgc : Measurable gc := mG.comp measurable_subtype_coe
  let Good : Set (C×C) := {p | fc p.2∉range (gc p.1)}
  have mGood : MeasurableSet Good := by
    let Bad (i : ℕ) : Set (C×C) := {p | (gc p.1) i=fc p.2}
    have eq : Good=(⋃ i,Bad i)ᶜ := by ext p; change (¬∃ n,gc p.1 n=fc p.2)↔_; simp [Bad]
    rw [eq]
    apply MeasurableSet.compl
    exact MeasurableSet.iUnion (fun i=>
      measurableSet_eq_fun (((measurable_pi_apply i).comp mgc).comp measurable_fst)
        (mfc.comp measurable_snd))
  have sec (x : C) : {y | (x,y)∈Good}∈residual C := by
    have e : ({y | (x,y)∈Good}ᶜ : Set C)=⋃ i,{y : C | fc y=gc x i} := by
      ext y
      simp [Good,eq_comm]
    have H : IsMeagre ({y | (x,y)∈Good}ᶜ) := by
      rw [e]
      exact isMeagre_iUnion (fun i=>(hn (gc x i)).isMeagre)
    simpa only [IsMeagre,compl_compl] using H
  have hG : Good∈residual (C×C) :=
    Chapter4.CategoryNames.comeager_of_comeager_sections mGood.baireMeasurableSet
      (Filter.Eventually.of_forall sec)
  have hSwap : Prod.swap ⁻¹' Good∈residual (C×C) :=
    tendsto_residual_of_isOpenMap continuous_swap (Homeomorph.prodComm C C).isOpenMap hG
  obtain ⟨⟨x,y⟩,r₁,r₂⟩:=(dense_of_mem_residual (inter_mem hG hSwap)).nonempty
  exact ⟨x.val,y.val,r₂,r₁⟩

/-- Countably enumerated Borel subsets in an inclusion chain have
countable union. This is the positive-color obstruction used in lieu
of a general Borel linear-order smoothness theorem. -/
theorem Borel_rosters_uncountable_incomparable {X : Type u}
    [m : MeasurableSpace X] [StandardBorelSpace X]
    (G : X→(ℕ→HostCantor)) (mG : Measurable G)
    (unc : ¬(⋃ x,range (G x)).Countable) :
    ∃ x y,¬range (G x)⊆range (G y) ∧ ¬range (G y)⊆range (G x) := by
  have some : ∃ n : ℕ,¬(range (fun x=>G x n)).Countable := by
    by_contra! h
    have e : (⋃ x,range (G x))=⋃ n,range (fun x=>G x n) := by
      ext r
      simp only [mem_iUnion,mem_range]
      exact exists_comm
    exact unc (e.symm ▸ countable_iUnion h)
  obtain ⟨n,hn⟩:=some
  let f (x : X) := G x n
  have mf : Measurable f := (measurable_pi_apply n).comp mG
  let I := upgradeStandardBorel X
  have old : m=borel X := BorelSpace.measurable_eq
  obtain ⟨T,hT,cf,pT⟩:=mf.exists_continuous
  have changeMS : m≤@borel X T := old ▸ borel_anti hT
  let _ : TopologicalSpace X := T
  let _ : PolishSpace X := pT
  let _ : MeasurableSpace X := @borel X T
  let _ : BorelSpace X := ⟨rfl⟩
  have mg : Measurable G := mG.comp (measurable_id'' changeMS)
  obtain ⟨a,b,ha,hb⟩:=continuous_stock_rosters_uncountable_incomparable
    G mg f cf hn
  exact ⟨a,b,fun h=>ha (h (mem_range_self n)),fun h=>hb (h (mem_range_self n))⟩

end
end InvariantsUniversality.HomogeneousHost
#print axioms InvariantsUniversality.HomogeneousHost.Borel_rosters_uncountable_incomparable
