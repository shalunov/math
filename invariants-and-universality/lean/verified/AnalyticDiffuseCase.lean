module
public import SharpRepairFrontierMaps
import all SharpRepairPhysicalAccount
import all SharpRepairFrontierMaps

public section
set_option linter.unusedSectionVars false
open MeasureTheory Set Function Filter
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
open scoped ENNReal Function.Involutive
namespace InvariantsUniversality.Transport.AnalyticDiffuse

variable {X B : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace X] [PolishSpace X]
    [BorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]

private theorem swap_prod_fair_preserves (ρ : Measure (X × X)) [IsFiniteMeasure ρ]
    (h : ρ.map (Prod.swap : X × X → X × X)=ρ) :
    MeasurePreserving (Prod.map (Prod.swap : X × X → X × X) (id : Stream → Stream))
      (ρ.prod (fair ℕ)) (ρ.prod (fair ℕ)) := by
  refine ⟨measurable_swap.prodMap measurable_id,?_⟩
  rw [← Measure.map_prod_map ρ (fair ℕ) measurable_swap measurable_id,h,Measure.map_id]

set_option maxHeartbeats 2500000 in
/-- Symmetric exact-marginal physical pair laws on a diffuse chart may
be replayed by a genuine measure-preserving involution in the original
orbits. The old pair's failure of the given Borel equivalence is retained
on its exact degree law. No assumption of absolute continuity of the
pair law with respect to the independent product is used. -/
theorem diffuse_analytic_symmetric_replay
    (μ : Measure X) [IsFiniteMeasure μ] (η : Measure B) [IsFiniteMeasure η]
    (chart : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (aF : AnalyticSet {z : X × X | F.r z.1 z.2})
    (ref : B → X) (hRef : ∀ᵐ z ∂η.prod (fair ℕ), F.r (ref z.1) (chart.toFun z))
    (E : Setoid X) (mE : MeasurableSet {z : X × X | E.r z.1 z.2})
    (ρ : Measure (X × X)) [IsFiniteMeasure ρ] (hρ : ρ.fst=μ)
    (hSym : ρ.map (Prod.swap : X × X → X × X)=ρ)
    (hOrbit : ∀ᵐ p ∂ρ, F.r p.1 p.2) :
    ∃ f : X → X, MeasurePreserving f μ μ ∧ Involutive f ∧ (∀ x, F.r x (f x)) ∧
      ρ {z | ¬ E.r z.1 z.2} ≤ μ {x | ¬ E.r x (f x)} := by
  classical
  let W := X × X
  let T := W × Stream
  let law := ρ.prod (fair ℕ)
  let σ : T → T := Prod.map (Prod.swap : W → W) id
  have hσ : MeasurePreserving σ law law := swap_prod_fair_preserves ρ hSym
  have iσ : Involutive σ := fun _ => rfl
  let Y (w : W) := chart.invFun w.1
  have hY : MeasurePreserving Y ρ (η.prod (fair ℕ)) :=
    chart.invPreserving.comp ⟨measurable_fst,hρ⟩
  let y (a : T) := a.1.1
  have hy : MeasurePreserving y law μ := ⟨measurable_fst.comp measurable_fst,by
    change law.map (Prod.fst ∘ Prod.fst)=μ
    rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    exact hρ⟩
  let read := chart.toFun
  let Q (a : T) := (a,σ a)
  have hQ : Measurable Q := measurable_id.prodMk hσ.measurable
  let κ : ℕ → Measure (T × T) := fun _ => law.map Q
  let κ₀ : ℕ → Measure T := fun _ => 0
  let _ (i : ℕ) : IsFiniteMeasure (κ i) := law.isFiniteMeasure_map _
  have hκ (i : ℕ) : (κ i).fst ≪ law ∧ (κ i).snd ≪ law := by
    constructor
    · change (law.map Q).map Prod.fst ≪ law
      rw [Measure.map_map measurable_fst hQ]
      change law.map id ≪ law
      rw [Measure.map_id]
    · change (law.map Q).map Prod.snd ≪ law
      rw [Measure.map_map measurable_snd hQ]
      change law.map σ ≪ law
      rw [hσ.map_eq]
  let RE (_ : Unit) : Set (X × X) := {z | E.r z.1 z.2}
  obtain ⟨J,hRead,hPairs,_⟩ := transfer_preserving_visible_inequivalences
    (I:=Unit) (K:=Unit) η ρ hY (c:=fun _ => 0) measurable_const
    (read:=read) chart.preserving.measurable (p:=fun _ => id) (fun _ => measurable_id)
    (E:=RE) (fun _ => mE) (fun _ => E.iseqv) (ℓ:=fun _ => 0) measurable_const
    (fun _ => univ) (fun _ => MeasurableSet.univ) (ae_of_all _ (fun _ => mem_univ _))
    κ κ₀ hκ (fun _ => Measure.AbsolutelyContinuous.zero _)
    (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ => ())
    (fun _ _ => Classical.choice ‹Nonempty X›) (fun _ => measurable_const)
    (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => measure_empty)
  let JX := J.trans chart
  have hReadOld : ∀ᵐ a ∂law, read (Y a.1)=y a :=
    ae_transport_preserving hy chart.rightInv
  have hSwapOld : ∀ᵐ a ∂law, read (Y (σ a).1)=a.1.2 :=
    ae_transport_preserving hσ hReadOld
  have hFst : MeasurePreserving Prod.fst law ρ := ⟨measurable_fst,by
    rw [show law.map Prod.fst = (ρ.prod (fair ℕ)).map Prod.fst from rfl,
      Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hRef₁ := ae_transport_preserving J.preserving hRef
  have hRef₂ := ae_transport_preserving (hY.comp hFst) hRef
  have hTrans : ∀ᵐ a ∂law, F.r (y a) (JX.toFun a) := by
    filter_upwards [hRead,hReadOld,hRef₁,hRef₂] with a hr ho h₁ h₂
    change F.r (ref (J.toFun a).1) (chart.toFun (J.toFun a)) at h₁
    change read (Y a.1) = y a at ho
    change F.r (ref (Y a.1).1) (read (Y a.1)) at h₂
    change F.r (y a) (chart.toFun (J.toFun a))
    rw [hr.1] at h₁
    exact F.trans (F.symm (ho ▸ h₂)) h₁
  have hOrig : ∀ᵐ a ∂law, F.r a.1.1 a.1.2 :=
    ae_transport_preserving (P:=fun p : W => F.r p.1 p.2) hFst hOrbit
  have hPairOrbit : ∀ᵐ a ∂law, F.r (JX.toFun a) (JX.toFun (σ a)) := by
    filter_upwards [hTrans,ae_transport_preserving hσ hTrans,hOrig] with a h1 h2 h3
    exact F.trans (F.symm h1) (F.trans h3 h2)
  let raw (x : X) := JX.toFun (σ (JX.invFun x))
  have hRaw : MeasurePreserving raw μ μ :=
    JX.preserving.comp (hσ.comp JX.invPreserving)
  have hRawOrb : ∀ᵐ x ∂μ, F.r x (raw x) := by
    filter_upwards [JX.rightInv,ae_transport_preserving JX.invPreserving hPairOrbit] with x h1 h2
    change F.r (JX.toFun (JX.invFun x)) (raw x) at h2
    rwa [h1] at h2
  have hRawInv : ∀ᵐ x ∂μ, raw (raw x)=x := by
    filter_upwards [JX.rightInv,ae_transport_preserving (hσ.comp JX.invPreserving) JX.leftInv] with x h1 h2
    change JX.toFun (σ (JX.invFun (JX.toFun (σ (JX.invFun x)))))=x
    change JX.invFun (JX.toFun (σ (JX.invFun x))) = σ (JX.invFun x) at h2
    rw [h2,iσ,h1]
  let j (x : X) := (x,raw x)
  have hj : Measurable j := measurable_id.prodMk hRaw.measurable
  have emb : MeasurableEmbedding j :=
    hj.measurableEmbedding (fun _ _ he => congrArg Prod.fst he)
  let ξ := μ.map j
  let _ : IsFiniteMeasure ξ := Measure.isFiniteMeasure_map μ _
  have hξ : ∀ᵐ z ∂ξ, z ∈ {z : X × X | F.r z.1 z.2} := emb.ae_map_iff.2 hRawOrb
  obtain ⟨B₀,mB₀,hB₀,hfull⟩ := analytic_borel_carrier ξ aF (by
    rw [ae_iff] at hξ
    exact hξ)
  have hAj : ∀ᵐ x ∂μ, j x∈B₀ := emb.ae_map_iff.1 (by
    rw [ae_iff]
    exact hfull)
  let C₀ := {x | raw (raw x)=x ∧ j x∈B₀}
  have hC₀ : MeasurableSet C₀ :=
    (measurableSet_eq_fun (hRaw.measurable.comp hRaw.measurable) measurable_id).inter (hj mB₀)
  have hC₀a : ∀ᵐ x ∂μ, x ∈ C₀ := hRawInv.and hAj
  let C := C₀ ∩ raw ⁻¹' C₀
  have hC : MeasurableSet C := hC₀.inter (hRaw.measurable hC₀)
  have hCa : ∀ᵐ x ∂μ, x∈C := hC₀a.and (ae_transport_preserving (P:=fun x : X => x∈C₀) hRaw hC₀a)
  let f (x : X) := if x∈C then raw x else x
  have hf : Measurable f := hRaw.measurable.ite hC measurable_id
  have hEq : f =ᵐ[μ] raw := hCa.mono (fun _ hx => ite_eq_left hx)
  have hfp : MeasurePreserving f μ μ := ⟨hf,(Measure.map_congr hEq).trans hRaw.map_eq⟩
  have hInv : Involutive f := by
    intro x
    by_cases hx : x∈C
    · have hrx : raw x∈C := by
        refine ⟨hx.2,?_⟩
        change raw (raw x) ∈ C₀
        rw [hx.1.1]
        exact hx.1
      simp only [f,ite_eq_left hx,ite_eq_left hrx]
      exact hx.1.1
    · simp [f,hx]
  have hfo (x : X) : F.r x (f x) := by
    by_cases hx : x∈C
    · rw [show f x=raw x from ite_eq_left hx]
      exact hB₀ hx.1.2
    · rw [show f x=x from ite_eq_right hx]
  have hκa : ∀ᵐ a ∂law, a≠σ a →
      ¬E.r (read (Y a.1)) (read (Y (σ a).1)) → ¬E.r (JX.toFun a) (JX.toFun (σ a)) :=
    (ae_of_ae_map hQ.aemeasurable (hPairs 0)).mono fun _ h hne hh => (h hne).1 hh
  have hfRead : ∀ᵐ a ∂law, f (JX.toFun a)=JX.toFun (σ a) := by
    filter_upwards [JX.leftInv,ae_transport_preserving JX.preserving hEq] with a ha hb
    rw [hb]
    change JX.toFun (σ (JX.invFun (JX.toFun a)))=_
    rw [ha]
  have hScore : ∀ᵐ a ∂law, ¬E.r a.1.1 a.1.2 → ¬E.r (JX.toFun a) (f (JX.toFun a)) := by
    filter_upwards [hκa,hReadOld,hSwapOld,hfRead] with a hh h1 h2 h3 ha
    have hne : a≠σ a := fun h =>
      ha (by
        have he : a.1.1=a.1.2 := congrArg (fun z : T => z.1.1) h
        exact he ▸ E.refl a.1.1)
    rw [h3]
    apply hh hne
    rw [h1,h2]
    exact ha
  refine ⟨f,hfp,hInv,hfo,?_⟩
  have hBad : MeasurableSet {z : W | ¬ E.r z.1 z.2} := mE.compl
  have hGood : MeasurableSet {x | ¬ E.r x (f x)} := ((measurable_id.prodMk hf) mE).compl
  rw [← JX.preserving.map_eq,Measure.map_apply JX.preserving.measurable hGood]
  conv_lhs => rw [← show law.map Prod.fst=ρ from by
    rw [show law.map Prod.fst=(ρ.prod (fair ℕ)).map Prod.fst from rfl,
      Measure.map_fst_prod,measure_univ,one_smul],Measure.map_apply measurable_fst hBad]
  exact measure_mono_ae hScore

#print axioms diffuse_analytic_symmetric_replay

theorem analytic_pair_law_from_subplan (μ : Measure X) [IsFiniteMeasure μ]
    (F : Setoid X) (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (q : Measure (X × X)) [IsFiniteMeasure q] (h₁ : q.fst≤μ) (h₂ : q.snd≤μ)
    (hQ : ∀ᵐ z ∂q, F.r z.1 z.2 ∧ ¬ E.r z.1 z.2) :
    ∃ ρ : Measure (X × X), ∃ _ : IsFiniteMeasure ρ,
      ρ.fst=μ ∧ ρ.map (Prod.swap : X × X → X × X)=ρ ∧
      (∀ᵐ z ∂ρ, F.r z.1 z.2) ∧ ρ {z | ¬ E.r z.1 z.2}=q univ := by
  let s : X × X → X × X := Prod.swap
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let Q := c • (q+q.map s)
  have hQS : Q.map s=Q := by
    dsimp only [Q]
    rw [Measure.map_smul c measurable_swap.aemeasurable,Measure.map_add _ _ measurable_swap,
      Measure.map_map measurable_swap measurable_swap]
    change c • (q.map s+q.map id)=_
    rw [Measure.map_id,add_comm]
  have hF : Q.fst≤μ := by
    change (c • (q+q.map s)).map Prod.fst≤μ
    rw [Measure.map_smul c measurable_fst.aemeasurable,← Measure.fst,Measure.fst_add]
    have hs : (q.map s).fst=q.snd := by
      change (q.map s).map Prod.fst=q.map Prod.snd
      rw [Measure.map_map measurable_fst measurable_swap]
      rfl
    rw [hs]
    calc
      c • (q.fst+q.snd) ≤ c • (μ+μ) := by gcongr
      _ = μ := by
        rw [← two_smul ℝ≥0∞ μ,smul_smul]
        norm_num [c,ENNReal.inv_mul_cancel]
  let _ : IsFiniteMeasure Q := ⟨by
    rw [← Measure.fst_univ]
    exact (hF univ).trans_lt (measure_lt_top _ _)⟩
  let d := μ-Q.fst
  let diag (x : X) := (x,x)
  have md : Measurable diag := measurable_id.prodMk measurable_id
  let ρ := Q+d.map diag
  have hρF : ρ.fst=μ := by
    dsimp only [ρ]
    rw [Measure.fst_add]
    have hdiag : (d.map diag).fst=d := by
      change (d.map diag).map Prod.fst=d
      rw [Measure.map_map measurable_fst md]
      change d.map id=d
      exact Measure.map_id
    rw [hdiag,add_comm,Measure.sub_add_cancel_of_le hF]
  have hρS : ρ.map s=ρ := by
    dsimp only [ρ]
    rw [Measure.map_add _ _ measurable_swap,hQS,Measure.map_map measurable_swap md]
    rfl
  have hqS : ∀ᵐ z ∂q.map s, F.r z.1 z.2 ∧ ¬ E.r z.1 z.2 := by
    apply (MeasurableEquiv.prodComm : X×X ≃ᵐ X×X).measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hQ] with z hz
    exact ⟨F.symm hz.1,fun hh => hz.2 (E.symm hh)⟩
  have hqa : ∀ᵐ z ∂Q, F.r z.1 z.2 ∧ ¬ E.r z.1 z.2 :=
    Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨hQ,hqS⟩) c
  have hdA : ∀ᵐ z ∂d.map diag, z.1=z.2 :=
    (ae_map_iff md.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
      (ae_of_all _ (fun _ => rfl))
  have hf : ∀ᵐ z ∂ρ, F.r z.1 z.2 :=
    ae_add_measure_iff.2 ⟨hqa.mono (fun _ hz => hz.1),hdA.mono
      (fun z hz => hz ▸ F.refl z.1)⟩
  have hBad : MeasurableSet {z : X × X | ¬ E.r z.1 z.2} := mE.compl
  have hd0 : d.map diag {z | ¬ E.r z.1 z.2}=0 := by
    rw [Measure.map_apply md hBad]
    have hzero : diag ⁻¹' {z | ¬ E.r z.1 z.2} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => hx (E.refl x)
    rw [hzero,measure_empty]
  have hmass : Q {z | ¬ E.r z.1 z.2}=Q univ := by
    apply measure_congr
    filter_upwards [hqa] with z hz
    exact propext ⟨fun _ => mem_univ _,fun _ => hz.2⟩
  have hhalf : Q univ=q univ := by
    rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply measurable_swap MeasurableSet.univ,
      preimage_univ,← two_mul]
    change (2 : ℝ≥0∞)⁻¹ * (2 * q univ) = q univ
    rw [← mul_assoc]
    norm_num [ENNReal.inv_mul_cancel]
  let _ : IsFiniteMeasure ρ := ⟨by rw [← Measure.fst_univ,hρF]; exact measure_lt_top _ _⟩
  exact ⟨ρ,inferInstance,hρF,hρS,hf,by rw [Measure.add_apply,hmass,hd0,add_zero,hhalf]⟩


noncomputable def restrict_diffuse_chart (μ : Measure X) (η : Measure B) [SigmaFinite η]
    (J : TransferIso (η.prod (fair ℕ)) μ) (D : Set B) (mD : MeasurableSet D) :
    TransferIso ((η.restrict D).prod (fair ℕ)) (μ.restrict ((Prod.fst ∘ J.invFun) ⁻¹' D)) := by
  let S : Set (B × Stream) := Prod.fst ⁻¹' D
  let R : Set X := J.invFun ⁻¹' S
  let p := η.prod (fair ℕ)
  have mS : MeasurableSet S := measurable_fst mD
  have mR : MeasurableSet R := J.invPreserving.measurable mS
  have he : (η.restrict D).prod (fair ℕ) = p.restrict S := by
    rw [Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext z
    simp [S]
  have hr : J.toFun ⁻¹' R =ᵐ[p] S := by
    filter_upwards [J.leftInv] with a ha
    change (J.invFun (J.toFun a)∈S) = (a∈S)
    rw [ha]
  refine ⟨J.toFun,J.invFun,⟨J.preserving.measurable,?_⟩,⟨J.invPreserving.measurable,?_⟩,?_,?_⟩
  · change ((η.restrict D).prod (fair ℕ)).map J.toFun=μ.restrict R
    rw [he,← Measure.restrict_congr_set hr,← Measure.restrict_map J.preserving.measurable mR,
      J.preserving.map_eq]
  · change (μ.restrict R).map J.invFun = _
    rw [he,← Measure.restrict_map J.invPreserving.measurable mS,J.invPreserving.map_eq]
  · rw [he]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le J.leftInv
  · exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le J.rightInv

private theorem diffuse_readout_normalizes_outside (μ : Measure X) {D : Set X}
    (mD : MeasurableSet D) (F : Setoid X) (E : Setoid X)
    (f : X → X) (hf : MeasurePreserving f (μ.restrict D) (μ.restrict D))
    (hI : Involutive f) (hF : ∀ x, F.r x (f x)) :
    ∃ g : X → X, MeasurePreserving g μ μ ∧ Involutive g ∧
      (∀ x, F.r x (g x)) ∧
      (μ.restrict D) {x | ¬ E.r x (f x)}≤μ {x | ¬ E.r x (g x)} := by
  classical
  let C := D∩f⁻¹'D
  have mC : MeasurableSet C := mD.inter (hf.measurable mD)
  have hCa : ∀ᵐ x ∂μ.restrict D, x∈C :=
    (ae_restrict_mem mD).and (ae_transport_preserving (P:=fun x => x∈D) hf (ae_restrict_mem mD))
  let g : X → X := fun x => if x∈C then f x else x
  have hg : Measurable g := hf.measurable.ite mC measurable_id
  have hEq : g =ᵐ[μ.restrict D] f := hCa.mono fun _ hx => ite_eq_left hx
  have hOut : g =ᵐ[μ.restrict Dᶜ] id := (ae_restrict_mem mD.compl).mono fun x hx =>
    ite_eq_right (fun hc => hx hc.1)
  have hpg : MeasurePreserving g μ μ := ⟨hg,by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ:=μ) mD]
    rw [Measure.map_add _ _ hg,Measure.map_congr hEq,Measure.map_congr hOut,hf.map_eq,
      Measure.map_id,Measure.restrict_add_restrict_compl mD]⟩
  refine ⟨g,hpg,?_,?_,?_⟩
  · intro x
    by_cases hx : x∈C
    · have hy : f x∈C := by
        refine ⟨hx.2,?_⟩
        change f (f x)∈D
        rw [hI]
        exact hx.1
      simp only [g,ite_eq_left hx,ite_eq_left hy,hI x]
    · simp [g,hx]
  · intro x
    by_cases hx : x∈C
    · rw [show g x=f x from ite_eq_left hx]
      exact hF x
    · rw [show g x=x from ite_eq_right hx]
  · have hA : {x | ¬ E.r x (f x)} =ᵐ[μ.restrict D] {x | ¬ E.r x (g x)} :=
      hEq.mono (fun x hx => by change (¬E.r x (f x))=(¬E.r x (g x)); rw [hx])
    rw [measure_congr hA]
    exact Measure.restrict_le_self _

#print axioms analytic_pair_law_from_subplan
#print axioms restrict_diffuse_chart
#print axioms diffuse_readout_normalizes_outside


/-- All finite physical subplans, on the same original analytic relation,
with neither marginal allowed to exceed the original σ-finite law. -/
abbrev finiteCarriedSubplans (μ : Measure X) (F E : Setoid X) :=
  {q : Measure (X × X) // IsFiniteMeasure q ∧ q.fst≤μ ∧ q.snd≤μ ∧
    ∀ᵐ z ∂q, F.r z.1 z.2 ∧ ¬ E.r z.1 z.2}

/-- All actual Borel versions of involutions in the analytic-relation
full group; identities in the original space are modulo null. -/
abbrev diffuseFullGroupInvolutions (μ : Measure X) (F : Setoid X) :=
  {t : X → X // MeasurePreserving t μ μ ∧ (∀ᵐ x ∂μ, F.r x (t x)) ∧ ∀ᵐ x ∂μ, t (t x)=x}

omit [Nonempty X] in
private theorem graph_mass_diffuse_upper (μ : Measure X) [SigmaFinite μ]
    (F E : Setoid X) (mE : MeasurableSet {z : X×X | E.r z.1 z.2})
    (t : diffuseFullGroupInvolutions μ F) :
    μ {x | ¬ E.r x (t.1 x)} ≤ ⨆ q : finiteCarriedSubplans μ F E, q.1 univ := by
  let A := {x | ¬E.r x (t.1 x)}
  have mA : MeasurableSet A := ((measurable_id.prodMk t.2.1.measurable) mE).compl
  let Aₙ (n : ℕ) := A ∩ spanningSets μ n
  have mAₙ (n : ℕ) : MeasurableSet (Aₙ n) := mA.inter (measurableSet_spanningSets μ n)
  have hM : Monotone Aₙ := fun _ _ h => inter_subset_inter_right _ (monotone_spanningSets μ h)
  have eqU : (⋃ n, Aₙ n)=A := by
    simp only [Aₙ,← inter_iUnion,iUnion_spanningSets,inter_univ]
  let j (x : X) := (x,t.1 x)
  have hj : Measurable j := measurable_id.prodMk t.2.1.measurable
  have hEmb : MeasurableEmbedding j := hj.measurableEmbedding (fun _ _ he => congrArg Prod.fst he)
  change μ A≤_
  rw [← eqU,hM.measure_iUnion]
  apply iSup_le
  intro n
  let q := (μ.restrict (Aₙ n)).map j
  have hQm : q univ=μ (Aₙ n) := by
    dsimp only [q]
    rw [Measure.map_apply hj MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have hI : IsFiniteMeasure q := ⟨hQm ▸
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)⟩
  have h₁ : q.fst≤μ := by
    change ((μ.restrict _).map j).map Prod.fst≤μ
    rw [Measure.map_map measurable_fst hj]
    change (μ.restrict _).map id≤μ
    rw [Measure.map_id]
    exact Measure.restrict_le_self
  have h₂ : q.snd≤μ := by
    change ((μ.restrict _).map j).map Prod.snd≤μ
    rw [Measure.map_map measurable_snd hj]
    exact (Measure.map_mono Measure.restrict_le_self t.2.1.measurable).trans_eq t.2.1.map_eq
  have hq : ∀ᵐ z ∂q, F.r z.1 z.2 ∧ ¬E.r z.1 z.2 := by
    apply hEmb.ae_map_iff.2
    have h : ∀ᵐ x ∂μ.restrict (Aₙ n), F.r x (t.1 x) :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le t.2.2.1
    filter_upwards [h,ae_restrict_mem (mAₙ n)] with x hx ha
    exact ⟨hx,ha.1⟩
  rw [← hQm]
  exact le_iSup (fun q : finiteCarriedSubplans μ F E => q.1 univ) ⟨q,hI,h₁,h₂,hq⟩

omit [Nonempty X] [Nonempty B] in
set_option maxHeartbeats 2800000 in
/-- The full analytic-relation σ-finite diffuse corollary, with a Borel
conull representative of the chart allowed and both suprema extended. -/
theorem printed_diffuse_case_analytic_sigma_finite (μ : Measure X) [SigmaFinite μ]
    (η : Measure B) [SigmaFinite η] (J : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (aF : AnalyticSet {z : X × X | F.r z.1 z.2})
    (C : Set (B × Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFiber : ∀ z z' : B × Stream, z∈C → z'∈C → z.1=z'.1 → F.r (J.toFun z) (J.toFun z'))
    (E : Setoid X) (mE : MeasurableSet {z : X × X | E.r z.1 z.2}) :
    (⨆ t : diffuseFullGroupInvolutions μ F, μ {x | ¬ E.r x (t.1 x)}) =
      ⨆ q : finiteCarriedSubplans μ F E, q.1 univ := by
  classical
  apply le_antisymm
  · exact iSup_le (fun t => graph_mass_diffuse_upper μ F E mE t)
  · apply iSup_le
    intro q
    by_cases hn : Nonempty X
    swap
    · have hu : (univ : Set (X×X))=∅ := eq_empty_iff_forall_notMem.2 (fun p _ => hn ⟨p.1⟩)
      rw [hu,measure_empty]
      exact zero_le
    let _ : Nonempty X := hn
    let x₀ : X := Classical.choice hn
    let _ : Nonempty B := ⟨(J.invFun x₀).1⟩
    let ref (b : B) :=
      if hb : ∃ s : Stream, (b,s)∈C then J.toFun (b,Classical.choose hb) else x₀
    have hRef : ∀ᵐ z ∂η.prod (fair ℕ), F.r (ref z.1) (J.toFun z) := by
      filter_upwards [hC] with z hz
      have h : ∃ s : Stream, (z.1,s)∈C := ⟨z.2,hz⟩
      rw [show ref z.1=J.toFun (z.1,Classical.choose h) from dite_eq_left h]
      exact hFiber _ _ (Classical.choose_spec h) hz rfl
    let Bₙ (n : ℕ) := spanningSets η n
    let D (n : ℕ) := (Prod.fst ∘ J.invFun) ⁻¹' Bₙ n
    have mD (n : ℕ) : MeasurableSet (D n) :=
      (measurable_fst.comp J.invPreserving.measurable) (measurableSet_spanningSets η n)
    have hMono : Monotone D := fun _ _ hab => preimage_mono (monotone_spanningSets η hab)
    have hFullD (x : X) : ∃ n, x∈D n :=
      ⟨spanningSetsIndex η (J.invFun x).1,mem_spanningSetsIndex η _⟩
    let W (n : ℕ) := D n ×ˢ D n
    have wMono : Monotone W := fun _ _ hab => prod_mono (hMono hab) (hMono hab)
    have wFull : (⋃ n, W n)=univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨k,hk⟩ := hFullD z.1
      obtain ⟨l,hl⟩ := hFullD z.2
      exact mem_iUnion.2 ⟨max k l,hMono (le_max_left _ _) hk,hMono (le_max_right _ _) hl⟩
    rw [← wFull,wMono.measure_iUnion]
    apply iSup_le
    intro n
    let ν := μ.restrict (D n)
    let η' := η.restrict (Bₙ n)
    let _ : IsFiniteMeasure η' :=
      isFiniteMeasure_restrict.2 (ne_of_lt (measure_spanningSets_lt_top η n))
    let J' := restrict_diffuse_chart μ η J (Bₙ n) (measurableSet_spanningSets η n)
    let _ : IsFiniteMeasure ν := ⟨by
      have he : (η'.prod (fair ℕ)).map J'.toFun=ν := J'.preserving.map_eq
      rw [← he,Measure.map_apply J'.preserving.measurable MeasurableSet.univ,preimage_univ]
      exact measure_lt_top _ _⟩
    let q' := q.1.restrict (W n)
    let _ : IsFiniteMeasure q.1 := q.2.1
    let _ : IsFiniteMeasure q' := inferInstanceAs (IsFiniteMeasure (q.1.restrict (W n)))
    have hQa : ∀ᵐ p ∂q', F.r p.1 p.2 ∧ ¬ E.r p.1 p.2 :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le q.2.2.2.2
    have ha : q'.fst≤ν := by
      calc
        q'.fst ≤ (q.1.restrict (Prod.fst ⁻¹' D n)).fst :=
          Measure.map_mono (Measure.restrict_mono (fun _ hz => hz.1) le_rfl) measurable_fst
        _ = q.1.fst.restrict (D n) := (Measure.restrict_map measurable_fst (mD n)).symm
        _ ≤ ν := Measure.restrict_mono Subset.rfl q.2.2.1
    have hb : q'.snd≤ν := by
      calc
        q'.snd ≤ (q.1.restrict (Prod.snd ⁻¹' D n)).snd :=
          Measure.map_mono (Measure.restrict_mono (fun _ hz => hz.2) le_rfl) measurable_snd
        _ = q.1.snd.restrict (D n) := (Measure.restrict_map measurable_snd (mD n)).symm
        _ ≤ ν := Measure.restrict_mono Subset.rfl q.2.2.2.1
    have hRef' : ∀ᵐ z ∂η'.prod (fair ℕ), F.r (ref z.1) (J'.toFun z) := by
      change ∀ᵐ z ∂(η.restrict (Bₙ n)).prod (fair ℕ), F.r (ref z.1) (J.toFun z)
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hRef
    obtain ⟨ρ,hfin,hρ,hs,hO,hq⟩ := analytic_pair_law_from_subplan ν F E mE q' ha hb hQa
    let _ : IsFiniteMeasure ρ := hfin
    obtain ⟨f,hfp,hI,hF,hScore⟩ :=
      diffuse_analytic_symmetric_replay ν η' J' F aF ref hRef' E mE ρ hρ hs hO
    obtain ⟨g,hgp,hG,hGO,hGs⟩ := diffuse_readout_normalizes_outside μ (mD n) F E f hfp hI hF
    have hs : q.1 (W n) ≤ μ {x | ¬ E.r x (g x)} := by
      rw [← Measure.restrict_apply_univ,← hq]
      exact hScore.trans hGs
    exact hs.trans (le_iSup (fun t : diffuseFullGroupInvolutions μ F =>
      μ {x | ¬E.r x (t.1 x)}) ⟨g,hgp,ae_of_all _ hGO,ae_of_all _ hG⟩)

#print axioms printed_diffuse_case_analytic_sigma_finite

end InvariantsUniversality.Transport.AnalyticDiffuse
