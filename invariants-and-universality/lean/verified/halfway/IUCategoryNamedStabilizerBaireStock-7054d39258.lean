import IUCategoryNamedStabilizerProjectionStock
import IUChapter4ClosedOrdinalCorollariesStock
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Logic.Equiv.Nat
import IUCategoryAnalyticStripsStock
import Mathlib.Topology.DenseEmbedding

namespace InvariantsUniversality.Chapter4.CategoryAlgebra
open Set Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
  {f : X→W}

omit [TopologicalSpace X] in
theorem closure_image_preimage_of_dense (hf : DenseRange f)
    {U : Set W} (oU : IsOpen U) :
    closure (f '' (f ⁻¹' U))=closure U :=
  subset_antisymm (closure_mono (image_preimage_subset f U))
    (closure_minimal (hf.subset_closure_image_preimage_of_isOpen oU) isClosed_closure)

theorem interior_preimage_closed_of_dense (hf : IsDenseInducing f)
    {U : Set W} (hU : IsClosed U) :
    f ⁻¹' interior U=interior (f ⁻¹' U) := by
  refine subset_antisymm (preimage_interior_subset_interior_preimage hf.continuous) ?_
  intro x hx
  have hm : interior (f ⁻¹' U)∈𝓝 x := isOpen_interior.mem_nhds hx
  have hT := hf.closure_image_mem_nhds hm
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset hT (closure_minimal (by
    rintro y ⟨z,hz,rfl⟩
    change z∈f ⁻¹' U
    exact interior_subset hz) hU)

def denseRegularOpenIso (hf : IsDenseInducing f) : RegularOpen W ≃o RegularOpen X where
  toFun U := ⟨f ⁻¹' U.val,by
    rw [hf.isInducing.closure_eq_preimage_closure_image,
      closure_image_preimage_of_dense hf.dense U.isOpen,
      ←interior_preimage_closed_of_dense hf isClosed_closure,U.2]⟩
  invFun V := regularizeOpen (f '' V.val)
  left_inv U := by
    apply Subtype.ext
    change interior (closure (f '' (f ⁻¹' U.val)))=U.val
    rw [closure_image_preimage_of_dense hf.dense U.isOpen,U.2]
  right_inv V := by
    apply Subtype.ext
    change f ⁻¹' interior (closure (f '' V.val))=V.val
    rw [interior_preimage_closed_of_dense hf isClosed_closure,
      ←hf.isInducing.closure_eq_preimage_closure_image,V.2]
  map_rel_iff' := by
    intro U V
    refine ⟨fun h=>?_,preimage_mono⟩
    have hm : f '' (f ⁻¹' U.val) ⊆ f '' (f ⁻¹' V.val) := image_mono h
    have hh := interior_mono (closure_mono hm)
    rwa [closure_image_preimage_of_dense hf.dense U.isOpen,
      closure_image_preimage_of_dense hf.dense V.isOpen,U.2,V.2] at hh

theorem regularizeOpen_preimage_dense (hf : IsDenseInducing f)
    {U : Set W} (hU : IsOpen U) :
    f ⁻¹' (regularizeOpen U).val=(regularizeOpen (f ⁻¹' U)).val := by
  change f ⁻¹' interior (closure U)=interior (closure (f ⁻¹' U))
  rw [hf.isInducing.closure_eq_preimage_closure_image,
    closure_image_preimage_of_dense hf.dense hU,
    interior_preimage_closed_of_dense hf isClosed_closure]

#print axioms denseRegularOpenIso
#print axioms regularizeOpen_preimage_dense
end
end InvariantsUniversality.Chapter4.CategoryAlgebra

namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

private theorem denseInducing_comp {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A→B} {g : B→C} (hg : IsDenseInducing g) (hf : IsDenseInducing f) :
    IsDenseInducing (g ∘ f) :=
  ⟨hg.isInducing.comp hf.isInducing,hg.dense.comp hf.dense hg.continuous⟩

private theorem denseInducing_id (A : Type*) [TopologicalSpace A] : IsDenseInducing (@id A) :=
  ⟨IsInducing.id,surjective_id.denseRange⟩

/-- Actual complete category-algebra isomorphism retaining each
regular-open first-coordinate test exactly. -/
theorem exists_regularOpen_absorption {W X : Type*}
    [TopologicalSpace W] [PolishSpace W] [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (p : W→X) (hp : Continuous p) (hcat : Tendsto p (residual W) (residual X))
    (s : X→W) (sc : Continuous s) (so : IsOpenMap s) (hs : LeftInverse p s) :
    ∃ J : RegularOpen (X×(ℕ→ℕ)) ≃o RegularOpen (W×(ℕ→ℕ)),
      ∀ U : RegularOpen X,
        J (regularizeOpen (Prod.fst ⁻¹' U.val))=
          regularizeOpen ((p ∘ Prod.fst) ⁻¹' U.val) := by
  obtain ⟨X₀,W₀,q,D,hX,hXg,hW,hWg,hD,hDg,hQD,hQDg,hread,H,hH⟩ :=
    exists_projection_preserving_absorption p hp hcat s sc so hs
  let _ : PolishSpace X₀ := gdelta_subtype_polish hXg
  let _ : PolishSpace W₀ := gdelta_subtype_polish hWg
  let _ : PolishSpace D := gdelta_subtype_polish hDg
  let _ : PolishSpace (q ⁻¹' D) := gdelta_subtype_polish hQDg
  let iX (x : D×(ℕ→ℕ)) : X×(ℕ→ℕ) := (x.1.val.val,x.2)
  let iW (w : (q ⁻¹' D)×(ℕ→ℕ)) : W×(ℕ→ℕ) := (w.1.val.val,w.2)
  have hiX : IsDenseInducing iX :=
    (denseInducing_comp (dense_of_mem_residual hX).isDenseInducing_val
      (dense_of_mem_residual hD).isDenseInducing_val).prodMap (denseInducing_id _)
  have hiW : IsDenseInducing iW :=
    (denseInducing_comp (dense_of_mem_residual hW).isDenseInducing_val
      (dense_of_mem_residual hQD).isDenseInducing_val).prodMap (denseInducing_id _)
  have hHS : IsDenseInducing H.symm :=
    ⟨H.symm.isEmbedding.isInducing,H.symm.surjective.denseRange⟩
  let J₀ := denseRegularOpenIso hiX
  let M := denseRegularOpenIso hHS
  let J₁ := denseRegularOpenIso hiW
  let J := (J₀.trans M).trans J₁.symm
  refine ⟨J,fun U=>J₁.injective ?_⟩
  have hM : J₁ (J (regularizeOpen (Prod.fst ⁻¹' U.val))) =
      M (J₀ (regularizeOpen (Prod.fst ⁻¹' U.val))) := by simp [J]
  rw [hM]
  apply Subtype.ext
  change H.symm ⁻¹' (iX ⁻¹' (regularizeOpen (Prod.fst ⁻¹' U.val)).val) =
    iW ⁻¹' (regularizeOpen ((p ∘ Prod.fst) ⁻¹' U.val)).val
  have hIX := regularizeOpen_preimage_dense hiX (U.isOpen.preimage continuous_fst)
  have hIW := regularizeOpen_preimage_dense hiW (U.isOpen.preimage (hp.comp continuous_fst))
  rw [hIX,hIW,regularizeOpen_preimage_dense hHS
    ((U.isOpen.preimage continuous_fst).preimage hiX.continuous)]
  congr 2
  ext w
  change (iX (H.symm w)).1 ∈ U.val ↔ p (iW w).1∈U.val
  have e := congrArg Subtype.val (hH (H.symm w))
  rw [Homeomorph.apply_symm_apply] at e
  change (q w.1.val).val=(H.symm w).1.val.val at e
  change (H.symm w).1.val.val∈U.val ↔ p w.1.val.val∈U.val
  rw [←e,hread]

#print axioms exists_regularOpen_absorption
end
end InvariantsUniversality.Chapter4.CategoryAbsorption

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.CategoryAbsorption
open scoped Classical Topology
noncomputable section

theorem eventually_sum_iff {X Z : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Z] [BaireSpace Z] (P : X⊕Z→Prop) :
    (∀ᵇ q : X⊕Z,P q) ↔ (∀ᵇ x,P (.inl x)) ∧ (∀ᵇ z,P (.inr z)) := by
  constructor
  · intro h
    exact ⟨(tendsto_residual_of_isOpenMap continuous_inl isOpenMap_inl).eventually h,
      (tendsto_residual_of_isOpenMap continuous_inr isOpenMap_inr).eventually h⟩
  · rintro ⟨hX,hZ⟩
    obtain ⟨GX,sX,gX,dX⟩ := mem_residual.mp hX
    obtain ⟨GZ,sZ,gZ,dZ⟩ := mem_residual.mp hZ
    obtain ⟨UX,oX,eX⟩ := gX.eq_iInter_nat
    obtain ⟨UZ,oZ,eZ⟩ := gZ.eq_iInter_nat
    have dUX (n : ℕ) : Dense (UX n) := dX.mono (eX ▸ iInter_subset UX n)
    have dUZ (n : ℕ) : Dense (UZ n) := dZ.mono (eZ ▸ iInter_subset UZ n)
    let Q (n : ℕ) := Sum.inl '' UX n ∪ Sum.inr '' UZ n
    have hQ (n : ℕ) : IsOpen (Q n) :=
      (isOpenMap_inl _ (oX n)).union (isOpenMap_inr _ (oZ n))
    have hd (n : ℕ) : Dense (Q n) := by
      apply dense_iff_inter_open.mpr
      intro O hO hN
      obtain ⟨a,ha⟩ := hN
      cases a with
      | inl x =>
        obtain ⟨y,hy,hu⟩ := (dUX n).inter_open_nonempty (Sum.inl ⁻¹' O)
          (hO.preimage continuous_inl) ⟨x,ha⟩
        exact ⟨.inl y,hy,Or.inl ⟨y,hu,rfl⟩⟩
      | inr z =>
        obtain ⟨y,hy,hu⟩ := (dUZ n).inter_open_nonempty (Sum.inr ⁻¹' O)
          (hO.preimage continuous_inr) ⟨z,ha⟩
        exact ⟨.inr y,hy,Or.inr ⟨y,hu,rfl⟩⟩
    have hAll : ∀ᵇ q, ∀ n,q∈Q n :=
      eventually_countable_forall.mpr fun n=>residual_of_dense_open (hQ n) (hd n)
    filter_upwards [hAll] with q hq
    cases q with
    | inl x =>
      apply sX
      rw [eX]
      apply mem_iInter.mpr
      intro n
      have h := hq n
      simpa [Q] using h
    | inr z =>
      apply sZ
      rw [eZ]
      apply mem_iInter.mpr
      intro n
      have h := hq n
      simpa [Q] using h

/-- Exact comparison at every pair of continuous, category-preserving
projections: adjoin the same open identity branch before absorption,
so no open-projection assumption on the actual maps is made. -/
theorem namedStabilizer_comparison_via_absorption
    {X W Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [PolishSpace W] [Nonempty X]
    [MeasurableSpace Y] [Nonempty Y]
    {jX : X→ℕ→Bool} (hX : MeasurableEmbedding jX)
    {jY : Y→ℕ→Bool} (hY : MeasurableEmbedding jY)
    (F : X→X→Prop) (hF : ∀ x,F x x) (R : Y→Y→Prop) (hR : ∀ y,R y y)
    (f : X→Y) (mf : Measurable f)
    (p₀ p₁ : W→X) (hp₀ : Continuous p₀) (hp₁ : Continuous p₁)
    (hcat₀ : Tendsto p₀ (residual W) (residual X))
    (hcat₁ : Tendsto p₁ (residual W) (residual X))
    (hStab :
      let x : NicePointName (X:=X×(ℕ→ℕ)) jX := toNicePoint hX Prod.fst measurable_fst
      let y : NicePointName (X:=X×(ℕ→ℕ)) jY := toNicePoint hY (f ∘ Prod.fst) (mf.comp measurable_fst)
      ∀ e : RegularOpen (X×(ℕ→ℕ))≃o RegularOpen (X×(ℕ→ℕ)),
        namedRelated hY R (substitutePoint e hY y) y ↔
          namedRelated hX F (substitutePoint e hX x) x) :
    (∀ᵇ w : W, R (f (p₀ w)) (f (p₁ w))) ↔ ∀ᵇ w : W, F (p₀ w) (p₁ w) := by
  let P₀ : W⊕X→X := Sum.elim p₀ id
  let P₁ : W⊕X→X := Sum.elim p₁ id
  have c₀ : Continuous P₀ := hp₀.sumElim continuous_id
  have c₁ : Continuous P₁ := hp₁.sumElim continuous_id
  have cat (p : W→X) (h : Tendsto p (residual W) (residual X)) :
      Tendsto (Sum.elim p id : W⊕X→X) (residual _) (residual _) := by
    intro A hA
    apply (eventually_sum_iff (fun w : W⊕X => Sum.elim p id w∈A)).mpr
    exact ⟨h.eventually hA,hA⟩
  let _ : Nonempty (W⊕X) := ⟨Sum.inr (Classical.choice (inferInstance : Nonempty X))⟩
  let _ : MeasurableSpace (W⊕X) := borel _
  let _ : BorelSpace (W⊕X) := ⟨rfl⟩
  obtain ⟨J₀,hJ₀⟩ := exists_regularOpen_absorption P₀ c₀ (cat p₀ hcat₀)
    Sum.inr continuous_inr isOpenMap_inr (fun _=>rfl)
  obtain ⟨J₁,hJ₁⟩ := exists_regularOpen_absorption P₁ c₁ (cat p₁ hcat₁)
    Sum.inr continuous_inr isOpenMap_inr (fun _=>rfl)
  have h := namedStabilizer_compares_two_projections hX hY F R f mf P₀ P₁
    c₀ c₁ (cat p₀ hcat₀) (cat p₁ hcat₁) J₀ J₁ hJ₀ hJ₁ hStab
  constructor
  · intro hR'
    have hr := (eventually_sum_iff (fun w=>R (f (P₀ w)) (f (P₁ w)))).mpr
      ⟨hR',Eventually.of_forall fun x=>hR (f x)⟩
    exact ((eventually_sum_iff (fun w=>F (P₀ w) (P₁ w))).mp (h.mp hr)).1
  · intro hF'
    have hf := (eventually_sum_iff (fun w=>F (P₀ w) (P₁ w))).mpr
      ⟨hF',Eventually.of_forall hF⟩
    exact ((eventually_sum_iff (fun w=>R (f (P₀ w)) (f (P₁ w)))).mp (h.mpr hf)).1

#print axioms eventually_sum_iff
#print axioms namedStabilizer_comparison_via_absorption
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.CategoryAbsorption
open InvariantsUniversality.Chapter4.AnalyticBaire
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.BorelIndependence
open scoped Classical Topology
noncomputable section

private def orbitTwist {G X : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    X×G ≃ₜ X×G where
  toFun q := (q.2 • q.1,q.2)
  invFun q := (q.2⁻¹ • q.1,q.2)
  left_inv q := by rcases q with ⟨x,g⟩; simp
  right_inv q := by rcases q with ⟨x,g⟩; simp
  continuous_toFun := (continuous_snd.smul continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_snd.inv.smul continuous_fst).prodMk continuous_snd

/-- The actual preservation and reflection argument, after descending
the name. No open set requirement on analytic bad-pair projections is
assumed. -/
theorem descended_stabilizer_reduces_on_comeager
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
    (hR : AnalyticSet {p : Y×Y | R p.1 p.2})
    (f : X→Y) (mf : Measurable f)
    (hStab :
      let x : NicePointName (X:=X×(ℕ→ℕ)) jX := toNicePoint hX Prod.fst measurable_fst
      let y : NicePointName (X:=X×(ℕ→ℕ)) jY := toNicePoint hY (f ∘ Prod.fst) (mf.comp measurable_fst)
      ∀ e : RegularOpen (X×(ℕ→ℕ))≃o RegularOpen (X×(ℕ→ℕ)),
        namedRelated hY R (substitutePoint e hY y) y ↔
          namedRelated hX F (substitutePoint e hX x) x) :
    ∃ V : Set X,MeasurableSet V ∧ V∈residual X ∧ ∀ x∈V,∀ y∈V,F x y↔R (f x) (f y) := by
  have hRefl (x : X) : F x x := (hF x x).mpr ⟨1,one_smul G x⟩
  let J := orbitTwist (G:=G) (X:=X)
  let p₀ : X×G→X := Prod.fst
  let p₁ : X×G→X := Prod.fst ∘ J
  have cat₀ : Tendsto p₀ (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst
  have cat₁ : Tendsto p₁ (residual _) (residual _) :=
    cat₀.comp (tendsto_residual_of_isOpenMap J.continuous J.isOpenMap)
  have hv : ∀ᵇ w : X×G, R (f w.1) (f (w.2 • w.1)) :=
    (namedStabilizer_comparison_via_absorption hX hY F hRefl R eR.refl f mf p₀ p₁
      continuous_fst (continuous_fst.comp J.continuous) cat₀ cat₁ hStab).mpr
      (Eventually.of_forall fun w=>(hF w.1 (w.2 • w.1)).mpr ⟨w.2,rfl⟩)
  have hGood := eventually_comeager_sections hv
  obtain ⟨V,mV,gV,dV⟩ := mem_residual.mp hGood
  have hPres (x : X) (hx : x∈V) (y : X) (hy : y∈V) (hxy : F x y) :
      R (f x) (f y) := by
    obtain ⟨g₀,rfl⟩ := (hF x y).mp hxy
    let Q := Homeomorph.mulRight g₀⁻¹
    have hq := tendsto_residual_of_isOpenMap Q.continuous Q.isOpenMap
    have hxsec : ∀ᵇ g : G, R (f x) (f (g • x)) := mV hx
    have hysec : ∀ᵇ g : G, R (f (g₀ • x)) (f (g • (g₀ • x))) := mV hy
    obtain ⟨g,hg⟩ := (dense_of_mem_residual (hxsec.and (hq.eventually hysec))).nonempty
    exact eR.trans hg.1 (eR.symm (by
      have hi := hg.2
      change R (f (g₀ • x)) (f ((g*g₀⁻¹) • (g₀ • x))) at hi
      simpa only [←mul_smul,inv_mul_cancel_right] using hi))
  let Bad : Set (X×X) := {p | ¬F p.1 p.2 ∧ R (f p.1) (f p.2)}
  have hBad : AnalyticSet Bad :=
    analytic_inter mF.compl.analyticSet (Chapter1.analytic_preimage_measurable hR (mf.prodMap mf))
  rcases analytic_strips_or_category_pair hBad with ⟨M,mM,nM,hM⟩|⟨Z,tZ,pZ,nZ,p,hp,hpBad,h0,h1⟩
  · have mm : MeasurableSet M := by
      rw [BorelSpace.measurable_eq (α:=X)]
      exact mM
    have hVRes : V∈residual X := mem_residual.mpr ⟨V,Subset.rfl,gV,dV⟩
    refine ⟨V∩Mᶜ,gV.measurableSet.inter mm.compl,inter_mem hVRes nM,?_⟩
    intro x hx y hy
    refine ⟨hPres x hx.1 y hy.1,fun r=>?_⟩
    by_contra hxy
    exact (hM (show (x,y)∈Bad from ⟨hxy,r⟩)).elim hx.2 hy.2
  · let _ : TopologicalSpace Z := tZ
    let _ : PolishSpace Z := pZ
    let _ : Nonempty Z := nZ
    have H := namedStabilizer_comparison_via_absorption hX hY F hRefl R eR.refl f mf
      (Prod.fst ∘ p) (Prod.snd ∘ p) (continuous_fst.comp hp) (continuous_snd.comp hp)
      h0 h1 hStab
    have hContra : ∀ᵇ w : Z,F (p w).1 (p w).2 :=
      H.mp (Eventually.of_forall fun w=>(hpBad (mem_range_self w)).2)
    obtain ⟨w,hw⟩ := (dense_of_mem_residual hContra).nonempty
    exact ((hpBad (mem_range_self w)).1 hw).elim

#print axioms descended_stabilizer_reduces_on_comeager
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

/-- The entire stabilizer criterion in the Baire-spare presentation,
with arbitrary Polish orbit source and analytic target. The next
identification changes the spare presentation, not the stabilization. -/
theorem stabilizer_generic_class_baire_spare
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
      (let x : NicePointName (X:=X×(ℕ→ℕ)) jX := toNicePoint hX Prod.fst measurable_fst
       ∃ z : NicePointName (X:=X×(ℕ→ℕ)) jY,
         ∀ e : RegularOpen (X×(ℕ→ℕ))≃o RegularOpen (X×(ℕ→ℕ)),
           namedRelated hY R (substitutePoint e hY z) z ↔
             namedRelated hX F (substitutePoint e hX x) x) := by
  constructor
  · rintro ⟨V,mV,hV,f,mf,hf⟩
    let g (x : X) : Y := if h : x∈V then f ⟨x,h⟩ else Classical.choice ‹Nonempty Y›
    have mg : Measurable g := Measurable.dite mf measurable_const mV
    have hr (x : X) (hx : x∈V) (y : X) (hy : y∈V) : F x y↔R (g x) (g y) := by
      simpa only [g,dite_eq_left hx,dite_eq_left hy] using hf ⟨x,hx⟩ ⟨y,hy⟩
    exact reduction_gives_exact_named_stabilizer (S:=ℕ→ℕ) hX hY F R V hV g mg hr
  · rintro ⟨z,hz⟩
    let t : ℕ ≃ Multiplicative ℤ := Equiv.intEquivNat.symm
    let _ : Group ℕ := t.group
    have hRefl (x : X) : F x x := (hF x x).mpr ⟨1,one_smul G x⟩
    obtain ⟨f,mf,hf⟩ := stabilize_projection_descends (S:=ℕ→ℕ) hX hY F hRefl R hR z hz
    let y : NicePointName (X:=X×(ℕ→ℕ)) jY := toNicePoint hY (f ∘ Prod.fst) (mf.comp measurable_fst)
    have hRep : namedRelated hY R y z :=
      (namedRelated_iff_of_residualEq hY
        (read_toNicePoint hY (f ∘ Prod.fst) (mf.comp measurable_fst)) EventuallyEq.rfl).mpr hf
    have hh (e : RegularOpen (X×(ℕ→ℕ))≃o RegularOpen (X×(ℕ→ℕ))) :=
      (named_stabilizer_replace_representative e hY eR y z hRep).trans (hz e)
    obtain ⟨V,mV,hV,hr⟩ :=
      descended_stabilizer_reduces_on_comeager hX hY F mF hF R eR hR f mf hh
    exact ⟨V,mV,hV,f ∘ Subtype.val,mf.comp measurable_subtype_coe,
      fun x y=>hr x.val x.property y.val y.property⟩

#print axioms stabilizer_generic_class_baire_spare
end
end InvariantsUniversality.Chapter4.CategoryNames
