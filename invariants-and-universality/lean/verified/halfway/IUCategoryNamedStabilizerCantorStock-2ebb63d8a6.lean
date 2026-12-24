import IUCategoryNamedStabilizerBaireStock
import Mathlib.Topology.MetricSpace.PiNat

namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section

abbrev IncreasingTape := {t : ℕ→ℕ // StrictMono t}

def cantorOnes (b : ℕ→Bool) : Set ℕ := {n | b n=true}
abbrev InfiniteOneCantor := {b : ℕ→Bool // (cantorOnes b).Infinite}

private theorem strictTape_ge (t : IncreasingTape) (n : ℕ) : n≤t.val n :=
  (t.property.strictMonoOn (s:=Iic n)).Iic_id_le n le_rfl

private theorem natOrderIso_id (e : ℕ ≃o ℕ) (n : ℕ) : e n=n := by
  have h₁ := (e.strictMono.strictMonoOn (s:=Iic n)).Iic_id_le n le_rfl
  have h₂ := (e.symm.strictMono.strictMonoOn (s:=Iic (e n))).Iic_id_le (e n) le_rfl
  exact le_antisymm (by simpa only [OrderIso.symm_apply_apply] using h₂) h₁

private def trackTape (t : IncreasingTape) : ℕ ≃o range t.val where
  toEquiv := Equiv.ofInjective t.val t.property.injective
  map_rel_iff' := fun {_ _} => t.property.le_iff_le

private theorem track_enum (t : IncreasingTape) (n : ℕ) :
    (enumerateAllowed (range t.val) (infinite_range_of_injective t.property.injective) n).val=t.val n := by
  let a := enumerateAllowed (range t.val) (infinite_range_of_injective t.property.injective)
  let b := trackTape t
  have h := natOrderIso_id (a.trans b.symm) n
  change (a n).val=(b n).val
  simpa only [OrderIso.trans_apply,OrderIso.apply_symm_apply] using
    congrArg (fun m=>(b m).val) h

def cantorTape (b : InfiniteOneCantor) : IncreasingTape :=
  ⟨fun n=>(enumerateAllowed (cantorOnes b.val) b.property n).val,
    fun _ _ h=>(enumerateAllowed (cantorOnes b.val) b.property).strictMono h⟩

def tapeCantor (t : IncreasingTape) : InfiniteOneCantor := by
  let b (n : ℕ) := decide (n∈range t.val)
  have eq : cantorOnes b=range t.val := by ext n; simp [cantorOnes,b]
  exact ⟨b,eq.symm ▸ infinite_range_of_injective t.property.injective⟩

theorem tapeCantor_cantorTape (b : InfiniteOneCantor) : tapeCantor (cantorTape b)=b := by
  apply Subtype.ext
  funext n
  change decide (n∈range (cantorTape b).val)=b.val n
  have h : n∈range (cantorTape b).val↔b.val n=true := by
    constructor
    · rintro ⟨m,rfl⟩
      exact (enumerateAllowed _ b.property m).property
    · intro hn
      obtain ⟨m,hm⟩ := (enumerateAllowed _ b.property).surjective ⟨n,hn⟩
      exact ⟨m,congrArg Subtype.val hm⟩
  cases e : b.val n
  · exact decide_eq_false_iff_not.mpr fun hx=>Bool.false_ne_true (e.symm.trans (h.mp hx))
  · exact decide_eq_true_eq.mpr (h.mpr e)

theorem cantorTape_tapeCantor (t : IncreasingTape) : cantorTape (tapeCantor t)=t := by
  apply Subtype.ext
  funext n
  have eq : cantorOnes (tapeCantor t).val=range t.val := by
    ext i
    simp [cantorOnes,tapeCantor]
  have he : (enumerateAllowed (cantorOnes (tapeCantor t).val) (tapeCantor t).property n).val =
      (enumerateAllowed (range t.val) (infinite_range_of_injective t.property.injective) n).val :=
    enumerateAllowed_eq_of_agree_through _ _ _ (fun i _=>eq ▸ Iff.rfl)
  exact he.trans (track_enum t n)

theorem continuous_cantorTape : Continuous cantorTape := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact continuous_enum_allowed (fun b : InfiniteOneCantor=>cantorOnes b.val)
    (fun b=>b.property) (fun i=>by
      exact isClopen_discrete {true} |>.preimage ((continuous_apply i).comp continuous_subtype_val)) n

theorem continuous_tapeCantor : Continuous tapeCantor := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply continuous_discrete_rng.mpr
  intro b
  have he : {t : IncreasingTape | n∈range t.val} =
      ⋃ i : Fin (n+1), {t : IncreasingTape | t.val i=n} := by
    ext t
    constructor
    · rintro ⟨i,hi⟩
      exact mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le (hi ▸ strictTape_ge t i)⟩,hi⟩
    · intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact ⟨i,hi⟩
  have hcl : IsClopen {t : IncreasingTape | n∈range t.val} := by
    rw [he]
    exact isClopen_iUnion_of_finite fun i =>
      (isClopen_discrete {n}).preimage ((continuous_apply (i:ℕ)).comp continuous_subtype_val)
  cases b
  · have h : (fun t : IncreasingTape=>(tapeCantor t).val n) ⁻¹' {false} =
        {t : IncreasingTape | n∈range t.val}ᶜ := by ext t; simp [tapeCantor]
    exact h.symm ▸ hcl.isClosed.isOpen_compl
  · have h : (fun t : IncreasingTape=>(tapeCantor t).val n) ⁻¹' {true} =
        {t : IncreasingTape | n∈range t.val} := by ext t; simp [tapeCantor]
    exact h.symm ▸ hcl.isOpen

def cantorIncreasingHomeomorph : InfiniteOneCantor ≃ₜ IncreasingTape where
  toFun := cantorTape
  invFun := tapeCantor
  left_inv := tapeCantor_cantorTape
  right_inv := cantorTape_tapeCantor
  continuous_toFun := continuous_cantorTape
  continuous_invFun := continuous_tapeCantor

def gapTrace (a : ℕ→ℕ) : ℕ→ℕ
  | 0 => a 0
  | n+1 => gapTrace a n + a (n+1)+1

def gapTape (a : ℕ→ℕ) : IncreasingTape :=
  ⟨gapTrace a,strictMono_nat_of_lt_succ fun n=>by
    change gapTrace a n < gapTrace a n+a (n+1)+1
    omega⟩

def tapeGap (b : IncreasingTape) (n : ℕ) : ℕ :=
  match n with
  | 0 => b.val 0
  | j+1 => b.val (j+1)-b.val j-1

theorem tapeGap_gapTape (a : ℕ→ℕ) : tapeGap (gapTape a)=a := by
  funext n
  cases n with
  | zero => rfl
  | succ j =>
    change gapTrace a j+a (j+1)+1-gapTrace a j-1=a (j+1)
    omega

theorem gapTape_tapeGap (b : IncreasingTape) : gapTape (tapeGap b)=b := by
  apply Subtype.ext
  funext n
  induction n with
  | zero => rfl
  | succ j ih =>
    change gapTrace (tapeGap b) j=b.val j at ih
    change gapTrace (tapeGap b) j+(b.val (j+1)-b.val j-1)+1=b.val (j+1)
    have h : b.val j < b.val (j+1) := b.property (Nat.lt_succ_self j)
    rw [ih]
    omega

theorem continuous_gapTape : Continuous gapTape := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  induction n with
  | zero => exact continuous_apply 0
  | succ j ih =>
    exact (ih.add (continuous_apply (j+1))).add continuous_const

theorem continuous_tapeGap : Continuous tapeGap := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact (continuous_apply 0).comp continuous_subtype_val
  | succ j =>
    have hh : Continuous (fun q : ℕ×ℕ=>q.1-q.2-1) := continuous_of_discreteTopology
    have hg : Continuous (fun q : IncreasingTape=>(q.val (j+1),q.val j)) :=
      ((continuous_apply (j+1)).comp continuous_subtype_val).prodMk
        ((continuous_apply j).comp continuous_subtype_val)
    exact hh.comp hg

def baireIncreasingHomeomorph : (ℕ→ℕ) ≃ₜ IncreasingTape where
  toFun := gapTape
  invFun := tapeGap
  left_inv := tapeGap_gapTape
  right_inv := gapTape_tapeGap
  continuous_toFun := continuous_gapTape
  continuous_invFun := continuous_tapeGap

theorem infiniteOneCantor_dense : Dense {b : ℕ→Bool | (cantorOnes b).Infinite} := by
  have hb := (PiNat.isTopologicalBasis_cylinders (E:=fun _=>Bool))
  apply hb.dense_iff.mpr
  rintro U ⟨x,n,rfl⟩ _
  let y (i : ℕ) := if i<n then x i else true
  have hTail : (range (fun k : ℕ=>n+k)).Infinite :=
    infinite_range_of_injective (by intro a b h; change n+a=n+b at h; omega)
  have hI : (cantorOnes y).Infinite := hTail.mono (by
    rintro i ⟨k,rfl⟩
    simp [cantorOnes,y])
  exact ⟨y,PiNat.mem_cylinder_iff.mpr (fun i hi=>by simp [y,hi]),hI⟩

def baireIntoCantor (a : ℕ→ℕ) : ℕ→Bool :=
  ((baireIncreasingHomeomorph.trans cantorIncreasingHomeomorph.symm) a).val

theorem baireIntoCantor_denseInducing : IsDenseInducing baireIntoCantor := by
  let H := baireIncreasingHomeomorph.trans cantorIncreasingHomeomorph.symm
  exact ⟨infiniteOneCantor_dense.isDenseInducing_val.isInducing.comp H.isEmbedding.isInducing,
    infiniteOneCantor_dense.denseRange_val.comp H.surjective.denseRange continuous_subtype_val⟩

#print axioms baireIntoCantor_denseInducing
end
end InvariantsUniversality.Chapter4.CategoryAbsorption


namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

/-- The common Cohen algebra can be fixed on Cantor space. This
identification is proved from dense-induced maps, not chosen anew
after the target relation. -/
theorem baire_spare_common_cohen (X : Type*) [TopologicalSpace X]
    [PolishSpace X] [Nonempty X] :
    Nonempty (RegularOpen (X×(ℕ→ℕ)) ≃o RegularOpen (ℕ→ℕ)) := by
  let V : Set X := clopenBasisDomain X
  have hVg : IsGδ V := clopenBasisDomain_gdelta X
  have hv : Dense V := dense_of_mem_residual (clopenBasisDomain_residual X)
  let _ : PolishSpace V := gdelta_subtype_polish hVg
  let _ : ZeroDimensionalSpace V := clopenBasisDomain_zeroDimensional X
  let _ : Nonempty V := hv.nonempty.to_subtype
  obtain ⟨c,hc⟩ := exists_closed_baire_code V
  let E := hc.isEmbedding.toHomeomorph
  let q : range c→Unit := fun _=>()
  have cq : Continuous q := continuous_const
  have oq : IsOpenMap q := by
    intro A _
    by_cases h : A.Nonempty
    · have eq : q '' A=univ := by
        obtain ⟨x,hx⟩ := h
        exact eq_univ_of_forall fun u=>⟨x,hx,Subsingleton.elim _ _⟩
      rw [eq]
      exact isOpen_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.image_empty]
      exact isOpen_empty
  have sq : Surjective q := fun u=>⟨E (Classical.choice inferInstance),Subsingleton.elim _ _⟩
  let D := liveBase q
  have dD : Dense D := dense_of_mem_residual (liveBase_residual oq)
  let _ : Nonempty D := dD.nonempty.to_subtype
  let _ : Unique D := ⟨⟨Classical.choice (inferInstance : Nonempty D)⟩,fun _=>Subsingleton.elim _ _⟩
  have hD : D=univ :=
    eq_univ_of_forall fun a =>
      show a∈D from (Subsingleton.elim (Classical.choice (inferInstance : Nonempty D)).val a) ▸
        (Classical.choice (inferInstance : Nonempty D)).property
  let R : (q ⁻¹' D) ≃ₜ range c :=
    (Homeomorph.setCongr (show q ⁻¹' D=univ by rw [hD,preimage_univ])).trans (Homeomorph.Set.univ _)
  let H : (ℕ→ℕ) ≃ₜ V×(ℕ→ℕ) :=
    ((Homeomorph.uniqueProd D (ℕ→ℕ)).symm.trans (codedOpenAbsorption hc.isClosed_range cq oq sq)).trans
      ((R.trans E.symm).prodCongr (Homeomorph.refl _))
  let i : V×(ℕ→ℕ)→X×(ℕ→ℕ) := fun p=>(p.1.val,p.2)
  have hi : IsDenseInducing i :=
    hv.isDenseInducing_val.prodMap ⟨IsInducing.id,surjective_id.denseRange⟩
  have hh : IsDenseInducing (i ∘ H) :=
    ⟨hi.isInducing.comp H.isEmbedding.isInducing,
      hi.dense.comp H.surjective.denseRange hi.continuous⟩
  exact ⟨denseRegularOpenIso hh⟩

theorem denseInducing_tendsto_residual {X W : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace W] [BaireSpace W] {f : X→W} (hf : IsDenseInducing f) :
    Tendsto f (residual X) (residual W) := by
  intro A hA
  obtain ⟨G,hGA,hG,hDense⟩ := mem_residual.mp hA
  obtain ⟨U,oU,hEq⟩ := hG.eq_iInter_nat
  have H (n : ℕ) : (f ⁻¹' U n)∈residual X := by
    have o := (oU n).preimage hf.continuous
    have d := hDense.mono (hEq ▸ iInter_subset U n)
    apply residual_of_dense_open o
    apply dense_iff_inter_open.mpr
    intro V oV hV
    obtain ⟨P,oP,hP⟩ := hf.isInducing.isOpen_iff.mp oV
    obtain ⟨x,hx⟩ := hV
    have hfx : f x∈P := by
      change x∈f ⁻¹' P
      rwa [hP]
    obtain ⟨y,hyP,hyU⟩ := d.inter_open_nonempty P oP ⟨f x,hfx⟩
    obtain ⟨w,hw,hwR⟩ := hf.dense.inter_open_nonempty (P∩U n)
      (oP.inter (oU n)) ⟨y,hyP,hyU⟩
    obtain ⟨z,rfl⟩ := hwR
    exact ⟨z,hP ▸ (show z∈f ⁻¹' P from hw.1),hw.2⟩
  have hBoth := countable_iInter_mem.mpr H
  apply mem_of_superset hBoth
  intro x hx
  exact hGA (hEq.symm ▸ mem_iInter.mpr (fun n=>mem_iInter.mp hx n))

#print axioms baire_spare_common_cohen
#print axioms denseInducing_tendsto_residual
end
end InvariantsUniversality.Chapter4.CategoryAbsorption

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.CategoryAbsorption
open scoped Classical Topology
noncomputable section

section conjugacy
variable {X W A Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W]
    [Nonempty X] [StandardBorelSpace X] [Nonempty W] [StandardBorelSpace W]
    [MeasurableSpace A] [Nonempty A] [MeasurableSpace Y] [Nonempty Y]

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] [StandardBorelSpace X] in
theorem nicePoint_eq_of_readEq {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (r s : NicePointName (X:=X) j)
    (h : readNicePoint hj r =ᵇ readNicePoint hj s) : r=s := by
  apply Subtype.ext
  have h' : j ∘ readNicePoint hj r =ᵇ j ∘ readNicePoint hj s :=
    h.mono fun _ hx=>congrArg j hx
  exact niceRealName_ext_of_residual_read _ _
    ((encode_readNicePoint hj r).symm.trans (h'.trans (encode_readNicePoint hj s)))

theorem named_exact_stabilizer_conjugates (J : RegularOpen X≃o RegularOpen W)
    {jA : A→ℕ→Bool} (hA : MeasurableEmbedding jA)
    {jY : Y→ℕ→Bool} (hY : MeasurableEmbedding jY)
    (F : A→A→Prop) (R : Y→Y→Prop)
    (x : NicePointName (X:=X) jA) (y : NicePointName (X:=X) jY)
    (h : ∀ e : RegularOpen X≃o RegularOpen X,
      namedRelated hY R (substitutePoint e hY y) y ↔
        namedRelated hA F (substitutePoint e hA x) x) :
    ∀ e : RegularOpen W≃o RegularOpen W,
      namedRelated hY R (substitutePoint e hY (substitutePoint J hY y)) (substitutePoint J hY y) ↔
        namedRelated hA F (substitutePoint e hA (substitutePoint J hA x)) (substitutePoint J hA x) := by
  intro e
  let d := (J.trans e).trans J.symm
  have hd : d.trans J=J.trans e := by
    apply OrderIso.ext
    funext u
    exact J.apply_symm_apply (e (J u))
  have hx : substitutePoint e hA (substitutePoint J hA x)=substitutePoint J hA (substitutePoint d hA x) := by
    rw [←substitutePoint_trans,←substitutePoint_trans,hd]
  have hy : substitutePoint e hY (substitutePoint J hY y)=substitutePoint J hY (substitutePoint d hY y) := by
    rw [←substitutePoint_trans,←substitutePoint_trans,hd]
  rw [hx,hy,namedRelated_substitute_iff,namedRelated_substitute_iff]
  exact h d

end conjugacy

section cantor
variable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]

def baireSpareIntoCantor (x : X×(ℕ→ℕ)) : X×(ℕ→Bool) :=
  (x.1,baireIntoCantor x.2)

theorem baireSpareIntoCantor_denseInducing (X : Type*) [TopologicalSpace X] :
    IsDenseInducing (baireSpareIntoCantor (X:=X)) :=
  (show IsDenseInducing (@id X) from ⟨IsInducing.id,surjective_id.denseRange⟩).prodMap
    baireIntoCantor_denseInducing

def cantorToBaireSpareRO (X : Type*) [TopologicalSpace X] :
    RegularOpen (X×(ℕ→Bool))≃o RegularOpen (X×(ℕ→ℕ)) :=
  denseRegularOpenIso (baireSpareIntoCantor_denseInducing X)

theorem cantorSpare_first_name {jX : X→ℕ→Bool} (hX : MeasurableEmbedding jX) :
    substitutePoint (cantorToBaireSpareRO X) hX
      (toNicePoint hX (Prod.fst : X×(ℕ→Bool)→X) measurable_fst) =
        toNicePoint hX (Prod.fst : X×(ℕ→ℕ)→X) measurable_fst := by
  let p := baireSpareIntoCantor (X:=X)
  let e := cantorToBaireSpareRO X
  have hf := baireSpareIntoCantor_denseInducing X
  have hp : Continuous p := hf.continuous
  have hCov (A : Set (X×(ℕ→Bool))) (mA : MeasurableSet A) :
      e (categoryTruth A mA.baireMeasurableSet) =
      categoryTruth (p ⁻¹' A) (hp.measurable mA).baireMeasurableSet := by
    apply (RegularOpen.eq_iff_residualEq _ _).mpr
    apply EventuallyEq.trans ?_ (categoryTruth_reads _ _).symm
    apply Filter.eventuallyEqSet_iff.mpr
    exact (denseInducing_tendsto_residual hf).eventually
      (Filter.eventuallyEqSet_iff.mp (categoryTruth_reads _ _))
  have h := substitute_toNicePoint_read e hp.measurable (denseInducing_tendsto_residual hf)
    hCov hX (Prod.fst : X×(ℕ→Bool)→X) measurable_fst
  apply nicePoint_eq_of_readEq
  exact h.trans (read_toNicePoint hX (Prod.fst : X×(ℕ→ℕ)→X) measurable_fst).symm

/-- An identification with the one fixed Cohen completion on Cantor,
for every nonempty Polish first-coordinate space. -/
theorem commonCohenAlgebra (X : Type*) [TopologicalSpace X] [PolishSpace X] [Nonempty X] :
    Nonempty (RegularOpen (X×(ℕ→Bool))≃o RegularOpen (ℕ→Bool)) := by
  obtain ⟨e⟩ := baire_spare_common_cohen X
  exact ⟨((cantorToBaireSpareRO X).trans e).trans
    (denseRegularOpenIso baireIntoCantor_denseInducing).symm⟩
end cantor

/-- First assertion of the printed 4.4.3 on its literal Cantor
spare and actual Boolean names. -/
theorem stabilizer_generic_class_cantor
    {G X Y : Type*} [TopologicalSpace G] [PolishSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty X] [Nonempty Y]
    {jX : X→ℕ→Bool} (hX : MeasurableEmbedding jX)
    {jY : Y→ℕ→Bool} (hY : MeasurableEmbedding jY)
    (F : X→X→Prop) (mF : MeasurableSet {p : X×X | F p.1 p.2})
    (hF : ∀ x y,F x y ↔ ∃ g : G,g • x=y)
    (R : Y→Y→Prop) (eR : Equivalence R)
    (hR : AnalyticSet {p : Y×Y | R p.1 p.2}) :
    (∃ V : Set X, MeasurableSet V ∧ V∈residual X ∧
      ∃ f : V→Y,Measurable f ∧ ∀ x y : V,F x.val y.val↔R (f x) (f y)) ↔
      (let x : NicePointName (X:=X×(ℕ→Bool)) jX := toNicePoint hX Prod.fst measurable_fst
       ∃ z : NicePointName (X:=X×(ℕ→Bool)) jY,
         ∀ e : RegularOpen (X×(ℕ→Bool))≃o RegularOpen (X×(ℕ→Bool)),
           namedRelated hY R (substitutePoint e hY z) z ↔
             namedRelated hX F (substitutePoint e hX x) x) := by
  let x : NicePointName (X:=X×(ℕ→Bool)) jX := toNicePoint hX Prod.fst measurable_fst
  let x' : NicePointName (X:=X×(ℕ→ℕ)) jX := toNicePoint hX Prod.fst measurable_fst
  let J := cantorToBaireSpareRO X
  have hx : substitutePoint J hX x=x' := cantorSpare_first_name hX
  have hx' : substitutePoint J.symm hX x'=x := by
    rw [←hx,substitutePoint_symm]
  rw [stabilizer_generic_class_baire_spare hX hY F mF hF R eR hR]
  constructor
  · rintro ⟨z,hz⟩
    have hh := named_exact_stabilizer_conjugates J.symm hX hY F R x' z hz
    rw [hx'] at hh
    exact ⟨substitutePoint J.symm hY z,hh⟩
  · rintro ⟨z,hz⟩
    have hh := named_exact_stabilizer_conjugates J hX hY F R x z hz
    rw [hx] at hh
    exact ⟨substitutePoint J hY z,hh⟩

#print axioms named_exact_stabilizer_conjugates
#print axioms cantorSpare_first_name
#print axioms commonCohenAlgebra
#print axioms stabilizer_generic_class_cantor
end
end InvariantsUniversality.Chapter4.CategoryNames
