module
public import SharpRepairFrontierMaps
public import OddOrbitCountableBoth
import all OddOrbitCountableBoth
public import SharpRepairBound
import all SharpRepairPhysicalAccount
import all SharpRepairFrontierFractional
import all SharpRepairFrontierMaps

public section
set_option linter.unusedSectionVars false
open MeasureTheory Set Function Filter
open InvariantsUniversality.Transport.Transfer
open scoped ENNReal Function.Involutive
namespace InvariantsUniversality.Transport.OddDiffuse

variable {G X B : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]

private theorem swap_pair_fst_snd (ρ : Measure (X × X)) :
    (ρ.map (Prod.swap : X × X → X × X)).fst=ρ.snd := by
  change (ρ.map Prod.swap).map Prod.fst=ρ.map Prod.snd
  rw [Measure.map_map measurable_fst measurable_swap]
  rfl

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
theorem diffuse_reversible_pair_replay
    (μ : Measure X) [IsFiniteMeasure μ] (η : Measure B) [IsFiniteMeasure η]
    (chart : TransferIso (η.prod (fair ℕ)) μ)
    (ref : B → X) (hRef : ∀ z : B × Stream, ∃ g : G, chart.toFun z = g • ref z.1)
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (E : Setoid X) (mE : MeasurableSet {z : X × X | E.r z.1 z.2})
    (ρ : Measure (X × X)) [IsFiniteMeasure ρ] (hρ : ρ.fst=μ)
    (hSym : ρ.map (Prod.swap : X × X → X × X)=ρ)
    (hOrbit : ∀ᵐ p ∂ρ, ∃ g : G, p.2=g • p.1) :
    ∃ f : X → X, MeasurePreserving f μ μ ∧ Involutive f ∧ (∀ x, ∃ g : G, f x=g • x) ∧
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
  have hTrans : ∀ᵐ a ∂law, ∃ g : G, JX.toFun a = g • y a := by
    filter_upwards [hRead,hReadOld] with a hr ho
    obtain ⟨g,hg⟩ := hRef (J.toFun a)
    obtain ⟨k,hk⟩ := hRef (Y a.1)
    refine ⟨g*k⁻¹,?_⟩
    change chart.toFun (J.toFun a)=_
    change read (Y a.1) = y a at ho
    rw [hg,hr.1,← ho]
    change _ = (g*k⁻¹) • chart.toFun (Y a.1)
    rw [hk,mul_smul,inv_smul_smul]
  have hOrig : ∀ᵐ a ∂law, ∃ g : G, a.1.2=g • a.1.1 := by
    have h : MeasurePreserving Prod.fst law ρ := ⟨measurable_fst,by
      rw [show law.map Prod.fst = (ρ.prod (fair ℕ)).map Prod.fst from rfl,
        Measure.map_fst_prod,measure_univ,one_smul]⟩
    exact ae_transport_preserving (P:=fun p : W => ∃ g : G, p.2=g • p.1) h hOrbit
  have hPairOrbit : ∀ᵐ a ∂law, ∃ g : G, JX.toFun (σ a)=g • JX.toFun a := by
    filter_upwards [hTrans,ae_transport_preserving hσ hTrans,hOrig] with a h1 h2 h3
    obtain ⟨g,hg⟩ := h1
    obtain ⟨k,hk⟩ := h2
    obtain ⟨t,ht⟩ := h3
    exact ⟨k*t*g⁻¹,by rw [hk,show y (σ a)=a.1.2 from rfl,ht,hg,
      mul_smul,inv_smul_smul,mul_smul]⟩
  let raw (x : X) := JX.toFun (σ (JX.invFun x))
  have hRaw : MeasurePreserving raw μ μ :=
    JX.preserving.comp (hσ.comp JX.invPreserving)
  have hRawOrb : ∀ᵐ x ∂μ, ∃ g : G, raw x=g • x := by
    filter_upwards [JX.rightInv,ae_transport_preserving JX.invPreserving hPairOrbit] with x h1 h2
    obtain ⟨g,hg⟩ := h2
    exact ⟨g,hg.trans (congrArg (fun z : X => g • z) h1)⟩
  have hRawInv : ∀ᵐ x ∂μ, raw (raw x)=x := by
    filter_upwards [JX.rightInv,ae_transport_preserving (hσ.comp JX.invPreserving) JX.leftInv] with x h1 h2
    change JX.toFun (σ (JX.invFun (JX.toFun (σ (JX.invFun x)))))=x
    change JX.invFun (JX.toFun (σ (JX.invFun x))) = σ (JX.invFun x) at h2
    rw [h2,iσ,h1]
  obtain ⟨g,hg,hgAct⟩ := borel_transporter_under_finite_law μ measurable_id hRaw.measurable
    mAct (V:=(univ : Set (X × G))) MeasurableSet.univ
  let C₀ := {x | raw (raw x)=x ∧ raw x=g x • x}
  have hC₀ : MeasurableSet C₀ :=
    (measurableSet_eq_fun (hRaw.measurable.comp hRaw.measurable) measurable_id).inter
      (measurableSet_eq_fun hRaw.measurable (mAct.comp (hg.prodMk measurable_id)))
  have hC₀a : ∀ᵐ x ∂μ, x ∈ C₀ := by
    filter_upwards [hRawInv,hRawOrb,hgAct] with x hi h ho
    obtain ⟨a,ha⟩ := h
    exact ⟨hi,(ho ⟨a,mem_univ _,ha.symm⟩).2.symm⟩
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
  have hfo (x : X) : ∃ a : G, f x=a • x := by
    by_cases hx : x∈C
    · exact ⟨g x,(ite_eq_left hx).trans hx.1.2⟩
    · exact ⟨1,(ite_eq_right hx).trans (one_smul G x).symm⟩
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


open InvariantsUniversality.Transport.SharpRepair

section Edges
variable {G X : Type*} [Group G] [MulAction G X]

/-- The actual orbit relation with precisely one Borel equivalence excised. -/
def actionOddEdges (E : Setoid X) : Set (X × X) :=
  {p | (∃ g : G, p.2=g • p.1) ∧ ¬ E.r p.1 p.2}

theorem actionOddEdges_depth_le (E : Setoid X) :
    physicalRepairDepth (actionOddEdges (G:=G) E) ≤ 1 := by
  apply (physicalRepairDepth_le_iff _ _).2
  intro q hA hF
  match q with
  | [] => simp
  | [u] => simp
  | [u,v] => simp
  | u :: v :: w :: xs =>
    let R (a b : X) := ∃ g : G, b=g • a
    have tr {a b c : X} : R a b → R b c → R a c := by
      rintro ⟨g,rfl⟩ ⟨k,rfl⟩
      exact ⟨k*g,mul_smul k g a |>.symm⟩
    have sy {a b : X} : R a b → R b a := by
      rintro ⟨g,rfl⟩
      exact ⟨g⁻¹,(inv_smul_smul g a).symm⟩
    have ha : R u.1 u.2 := (hA.2.1 u (by simp)).1
    have hb : R v.1 u.2 := (hA.2.2 (v.1,u.2) (by simp [pathBackward])).1
    have hc : R v.1 v.2 := (hA.2.1 v (by simp)).1
    have hd : R w.1 v.2 := (hA.2.2 (w.1,v.2) (by simp [pathBackward])).1
    have he : R w.1 w.2 := (hA.2.1 w (by simp)).1
    have h01 : R u.1 v.2 := tr ha (tr (sy hb) hc)
    have h12 : R v.1 w.2 := tr hc (tr (sy hd) he)
    have h02 : R u.1 w.2 := tr ha (tr (sy hb) h12)
    have bad {a b : X} (h : R a b) (n : (a,b) ∉ actionOddEdges (G:=G) E) : E.r a b := by
      by_contra! hn
      exact n ⟨h,hn⟩
    have hf₁ := (List.pairwise_cons.mp ((isShortcutFree_iff_pairwise _ _).mp hF))
    have e01 := bad h01 (hf₁.1 v (by simp))
    have e02 := bad h02 (hf₁.1 w (by simp))
    have e12 := bad h12 ((List.pairwise_cons.mp hf₁.2).1 w (by simp))
    exact ((hA.2.1 v (by simp)).2 (E.trans e12 (E.trans (E.symm e02) e01))).elim

variable [MeasurableSpace G] [StandardBorelSpace G]
    [TopologicalSpace G] [OpensMeasurableSpace G]
    [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem actionOddEdges_analytic (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    AnalyticSet (actionOddEdges (G:=G) E) := by
  let r (_ : Unit) : Set (X × X) := {p | E.r p.1 p.2}
  let F (_ _ : ℕ) : Set (Set Unit) := {s | () ∈ s}
  have h := calibratedOrbitEdge_analytic (G:=G) (X:=X) (K:=Unit)
    (color:=fun _ => 0) measurable_const (V:=fun _ _ => univ) (fun _ _ => isOpen_univ)
    (E:=r) (fun _ => mE) F mAct
  have eq : calibratedOrbitEdge (fun _ => 0) (fun _ _ => (univ : Set G)) r F = actionOddEdges (G:=G) E := by
    ext p
    constructor
    · rintro ⟨⟨g,_,hg⟩,h⟩
      exact ⟨⟨g,hg.symm⟩,h⟩
    · rintro ⟨⟨g,hg⟩,h⟩
      exact ⟨⟨g,mem_univ _,hg.symm⟩,h⟩
  rwa [eq] at h

end Edges

section Symmetrize
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]

theorem action_pair_law_from_subplan (μ : Measure X) [IsFiniteMeasure μ]
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (q : Measure (X × X)) [IsFiniteMeasure q] (h₁ : q.fst≤μ) (h₂ : q.snd≤μ)
    (hQ : ∀ᵐ z ∂q, z ∈ actionOddEdges (G:=G) E) :
    ∃ ρ : Measure (X × X), ∃ _ : IsFiniteMeasure ρ,
      ρ.fst=μ ∧ ρ.map (Prod.swap : X × X → X × X)=ρ ∧
      (∀ᵐ z ∂ρ, ∃ g : G, z.2=g • z.1) ∧ ρ {z | ¬ E.r z.1 z.2}=q univ := by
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
  have hqS : ∀ᵐ z ∂q.map s, z ∈ actionOddEdges (G:=G) E := by
    apply (MeasurableEquiv.prodComm : X×X ≃ᵐ X×X).measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hQ] with z hz
    obtain ⟨⟨g,hg⟩,hn⟩ := hz
    exact ⟨⟨g⁻¹,by change z.1=g⁻¹ • z.2; rw [hg,inv_smul_smul]⟩,fun hh => hn (E.symm hh)⟩
  have hqa : ∀ᵐ z ∂Q, z ∈ actionOddEdges (G:=G) E :=
    Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨hQ,hqS⟩) c
  have hdA : ∀ᵐ z ∂d.map diag, z.1=z.2 :=
    (ae_map_iff md.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
      (ae_of_all _ (fun _ => rfl))
  have hf : ∀ᵐ z ∂ρ, ∃ g : G, z.2=g • z.1 :=
    ae_add_measure_iff.2 ⟨hqa.mono (fun _ hz => hz.1),hdA.mono
      (fun _ hz => ⟨1,hz.symm.trans (one_smul _ _).symm⟩)⟩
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

end Symmetrize

#print axioms actionOddEdges_depth_le
#print axioms actionOddEdges_analytic
#print axioms action_pair_law_from_subplan
theorem odd_exists_total_conull_diffuse_chart {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N)
    (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N) (hpos : 0 < μ univ) :
    ∃ Q : LocalSpatialChart G X μ univ, Nonempty Q.base ∧ (∀ᵐ x ∂μ, x ∈ Q.carrier) := by
  classical
  obtain ⟨F,hF,hsub,hd,hFull⟩ := borel_action_spatial_charts_finite_invariant mAct μ hμ
    mN hN isOpen_univ (mem_univ (1 : G))
  let _c : Countable F := hF.to_subtype
  obtain ⟨Q,_,hQ⟩ := assemble_disjoint_local_spatial_charts μ (fun j : F => j.val)
    (fun i j h => hd i.property j.property (fun e => h (Subtype.ext e)))
    (fun j => (hsub _ j.property).2.2)
  have hBoth : (⋃ j : F, j.val.carrier) = (⋃ j ∈ F, j.carrier) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j.val,j.property,hj⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨⟨j,hj⟩,hx⟩
  have hConull : ∀ᵐ x ∂μ, x ∈ Q.carrier := by
    have aeH : ∀ᵐ x ∂μ, x ∉ N \ (⋃ j ∈ F, j.carrier) := by
      exact ae_iff.2 (show μ {x | ¬ x ∉ (N \ ⋃ j ∈ F, j.carrier)} = 0 by
        rw [show {x | ¬ x ∉ (N \ ⋃ j ∈ F, j.carrier)} = (N \ ⋃ j ∈ F, j.carrier) by
          ext x
          simp only [mem_ofPred_eq,not_not]]
        exact hFull)
    filter_upwards [hNμ,aeH] with x hx hxc
    rw [hQ,hBoth]
    by_contra h
    exact hxc ⟨hx,h⟩
  have hNon : Q.carrier.Nonempty := by
    by_contra h
    have he : Q.carrier = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hh := hConull
    rw [he,ae_iff] at hh
    exact (ne_of_gt hpos) (by simpa using hh)
  obtain ⟨y,hy⟩ := hNon
  obtain ⟨w,_⟩ := Q.equiv.surjective ⟨y,hy⟩
  let _nb : Nonempty Q.base := ⟨w.1⟩
  let _std : StandardBorelSpace Q.base := Q.measurableBase.standardBorel
  exact ⟨Q,_nb,hConull⟩

set_option maxHeartbeats 1600000 in
/-- The diffuse branch of odd correction, with an actual involution and
comparison against every finite physical subplan. -/
theorem diffuse_odd_action_involution_optimum {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N)
    (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N)
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    ∃ f : X → X, MeasurePreserving f μ μ ∧ Involutive f ∧
      (∀ x, ∃ g : G, f x=g • x) ∧
      ∀ (q : Measure (X × X)), q.fst≤μ → q.snd≤μ →
        (∀ᵐ p ∂q, p ∈ actionOddEdges (G:=G) E) →
        q univ ≤ μ {x | ¬ E.r x (f x)} := by
  classical
  by_cases hPos : 0 < μ univ
  · obtain ⟨chart,hNon,hConull⟩ := odd_exists_total_conull_diffuse_chart mAct μ hμ mN hN hNμ hPos
    let _ : Nonempty chart.base := hNon
    let _ : StandardBorelSpace chart.base := chart.measurableBase.standardBorel
    obtain ⟨η,finη,J,hJ⟩ := local_spatial_chart_as_transferIso μ chart hConull
    let _ : IsFiniteMeasure η := finη
    have hRef (z : chart.base × Stream) : ∃ g : G, J.toFun z = g • z.1.val := by
      obtain ⟨g,_,hg⟩ := chart.localOrbit z
      exact ⟨g,(hJ z).trans hg⟩
    let _ : UpgradedStandardBorel X := upgradeStandardBorel X
    let S := actionOddEdges (G:=G) E
    let p₀ : PhysicalFeasiblePlan μ μ S :=
      ⟨0,by change (0 : Measure (X×X)).map Prod.fst ≤ μ; rw [Measure.map_zero]; intro s; simp,
        by change (0 : Measure (X×X)).map Prod.snd ≤ μ; rw [Measure.map_zero]; intro s; simp,by simp⟩
    let x₀ := Classical.choice ‹Nonempty X›
    have hd : physicalRepairDepth S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (actionOddEdges_depth_le (G:=G) E)
    obtain ⟨P,hP,_⟩ := physical_repair_attains_global_optimum
      (actionOddEdges_analytic mAct E mE) x₀ x₀ p₀ hd
    obtain ⟨ρ,hfin,hρ,hSym,hOrb,hScore⟩ :=
      action_pair_law_from_subplan μ E mE P.law P.first P.second P.carried
    let _ : IsFiniteMeasure ρ := hfin
    obtain ⟨f,hfp,hI,hfOrb,hRest⟩ :=
      diffuse_reversible_pair_replay μ η J Subtype.val hRef mAct E mE ρ hρ hSym hOrb
    refine ⟨f,hfp,hI,hfOrb,?_⟩
    intro q h₁ h₂ hq
    let Q : PhysicalFeasiblePlan μ μ S := ⟨q,h₁,h₂,hq⟩
    exact (show Q.law univ ≤ P.law univ from hP ▸ le_iSup (fun W : PhysicalFeasiblePlan μ μ S =>
      W.law univ) Q).trans (hScore ▸ hRest)
  · refine ⟨id,MeasurePreserving.id μ,fun _ => rfl,
      fun x => ⟨1,(one_smul G x).symm⟩,?_⟩
    intro q h₁ _ _
    have h := h₁ univ
    rw [Measure.fst_univ,le_zero_iff.mp (le_of_not_gt hPos)] at h
    exact h.trans zero_le

#print axioms diffuse_odd_action_involution_optimum


open InvariantsUniversality.Transport.OddCorrection
open InvariantsUniversality.Transport.Frontier

section Branches
variable {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X]

private theorem graph_bound_for_actual_action (μ : Measure X) (E : Setoid X)
    (mE : MeasurableSet {x : X × X | E.r x.1 x.2}) (f : X → X)
    (hf : MeasurePreserving f μ μ) (hO : ∀ x, PhysicalOrbit (G:=G) x (f x)) :
    ∃ q : Measure (X×X), q.fst≤μ ∧ q.snd≤μ ∧
      (∀ᵐ p ∂q, p ∈ actionOddEdges (G:=G) E) ∧ q univ=violationScore μ E f := by
  let A := {x | ¬ E.r x (f x)}
  have mA : MeasurableSet A := ((measurable_id.prodMk hf.measurable) mE).compl
  let j (x : X) := (x,f x)
  have hj : Measurable j := measurable_id.prodMk hf.measurable
  have hEmb : MeasurableEmbedding j := hj.measurableEmbedding (fun _ _ e => congrArg Prod.fst e)
  let q := (μ.restrict A).map j
  refine ⟨q,?_,?_,?_,?_⟩
  · change ((μ.restrict A).map j).map Prod.fst≤μ
    rw [Measure.map_map measurable_fst hj]
    change (μ.restrict A).map id≤μ
    rw [Measure.map_id]
    exact Measure.restrict_le_self
  · change ((μ.restrict A).map j).map Prod.snd≤μ
    rw [Measure.map_map measurable_snd hj]
    exact (Measure.map_mono Measure.restrict_le_self hf.measurable).trans_eq hf.map_eq
  · apply hEmb.ae_map_iff.2
    exact (ae_restrict_mem mA).mono (fun x hx => ⟨hO x,hx⟩)
  · rw [show q=(μ.restrict A).map j from rfl,Measure.map_apply hj MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rfl

private theorem subplan_restrict_on_orbit_piece (μ : Measure X) (D : Set X)
    (mD : MeasurableSet D) (hD : ∀ g : G, ∀ x : X, g • x∈D ↔ x∈D)
    (q : Measure (X×X)) (h₁ : q.fst≤μ) (h₂ : q.snd≤μ) (E : Setoid X)
    (hQ : ∀ᵐ p ∂q, p ∈ actionOddEdges (G:=G) E) :
    let qD := q.restrict (Prod.fst ⁻¹' D)
    qD.fst≤μ.restrict D ∧ qD.snd≤μ.restrict D ∧
      (∀ᵐ p ∂qD, p ∈ actionOddEdges (G:=G) E ∧ p.1∈D) := by
  intro qD
  have he : (Prod.fst ⁻¹' D : Set (X×X)) =ᵐ[q] Prod.snd ⁻¹' D := by
    filter_upwards [hQ] with p hp
    obtain ⟨⟨g,hg⟩,_⟩ := hp
    change (p.1∈D) = (p.2∈D)
    rw [hg]
    exact propext (hD g p.1).symm
  refine ⟨?_,?_,?_⟩
  · change (q.restrict (Prod.fst ⁻¹' D)).map Prod.fst ≤ μ.restrict D
    rw [← Measure.restrict_map measurable_fst mD]
    exact Measure.restrict_mono Subset.rfl h₁
  · change (q.restrict (Prod.fst ⁻¹' D)).map Prod.snd ≤ μ.restrict D
    rw [Measure.restrict_congr_set he,← Measure.restrict_map measurable_snd mD]
    exact Measure.restrict_mono Subset.rfl h₂
  · have ha : ∀ᵐ p ∂qD, p∈actionOddEdges (G:=G) E :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hQ
    exact ha.and (ae_restrict_mem (measurable_fst mD))

private theorem paste_pmp_pieces (μ : Measure X) {D : Set X} (mD : MeasurableSet D)
    {f g : X → X} (hf : MeasurePreserving f (μ.restrict D) (μ.restrict D))
    (hg : MeasurePreserving g (μ.restrict Dᶜ) (μ.restrict Dᶜ)) (E : Setoid X)
    (mE : MeasurableSet {x : X×X | E.r x.1 x.2}) :
    let F := open Classical in fun x => if x∈D then f x else g x
    MeasurePreserving F μ μ ∧
      violationScore μ E F =
        violationScore (μ.restrict D) E f + violationScore (μ.restrict Dᶜ) E g := by
  classical
  intro F
  have hF : Measurable F := hf.measurable.ite mD hg.measurable
  have ha : F =ᵐ[μ.restrict D] f := (ae_restrict_mem mD).mono (fun _ h => ite_eq_left h)
  have hb : F =ᵐ[μ.restrict Dᶜ] g := (ae_restrict_mem mD.compl).mono (fun _ h => ite_eq_right h)
  have hp : (μ.restrict D).map F = μ.restrict D := (Measure.map_congr ha).trans hf.map_eq
  have hq : (μ.restrict Dᶜ).map F = μ.restrict Dᶜ := (Measure.map_congr hb).trans hg.map_eq
  constructor
  · exact ⟨hF,by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ:=μ) mD]
      rw [Measure.map_add _ _ hF,hp,hq,Measure.restrict_add_restrict_compl mD]⟩
  · have mA : MeasurableSet {x | ¬ E.r x (F x)} := ((measurable_id.prodMk hF) mE).compl
    have mv₁ : {x | ¬ E.r x (F x)} =ᵐ[μ.restrict D] {x | ¬ E.r x (f x)} :=
      ha.mono (fun x h => by change (¬ E.r x (F x)) = (¬ E.r x (f x)); rw [h])
    have mv₂ : {x | ¬ E.r x (F x)} =ᵐ[μ.restrict Dᶜ] {x | ¬ E.r x (g x)} :=
      hb.mono (fun x h => by change (¬ E.r x (F x)) = (¬ E.r x (g x)); rw [h])
    change μ {x | ¬ E.r x (F x)} = _
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ:=μ) mD]
    rw [Measure.add_apply,mv₁ |> measure_congr,mv₂ |> measure_congr]
    rfl

private theorem iterate_agrees_on_piece {D : Set X} {f g : X → X}
    (h : ∀ x ∈ D, f x = g x) (hg : ∀ x ∈ D, g x∈D) :
    ∀ (n : ℕ) (x : X), x∈D → (f^[n]) x=(g^[n]) x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h x hx]
    exact ih _ (hg x hx)

private theorem iterate_even_of_involutive {f : X → X} (h : Involutive f) :
    ∀ n : ℕ, ∀ x, (f^[2*n]) x = x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [show 2*(n+1)=2*n+1+1 by omega,Function.iterate_succ_apply,
      Function.iterate_succ_apply,h,ih]

end Branches


section CountableRatio
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X]

private theorem odd_balanced_orbit_card_ge_three {E : Setoid X} {x : X}
    (hx : physicalOddBalancedOrbit (G:=G) E x) :
    (3 : ℕ∞) ≤ ({y | PhysicalOrbit (G:=G) x y} : Set X).encard := by
  obtain ⟨k,hk,h⟩ := hx
  have hPos : 0 < k := by
    by_contra! hn
    have hn₀ : k=0 := Nat.eq_zero_of_le_zero hn
    have hh := h x (physicalOrbit_refl x)
    have ht : ({y | PhysicalOrbit (G:=G) x y ∧ E.r x y} : Set X).Nonempty :=
      ⟨x,physicalOrbit_refl x,E.refl x⟩
    have hp : 1 ≤ ({y | PhysicalOrbit (G:=G) x y ∧ E.r x y} : Set X).encard :=
      one_le_encard_iff_nonempty.mpr ht
    rw [hn₀,Nat.cast_zero] at hh
    exact one_ne_zero (le_antisymm (hp.trans hh) zero_le)
  rw [hk]
  exact_mod_cast (show 3≤2*k+1 by omega)

set_option maxHeartbeats 2100000 in
private theorem countable_odd_balance_mass_and_reciprocal
    (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X)
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hAct : ∀ g : G, Measurable (fun x : X => g • x))
    (hPres : ∀ g : G, μ.map (fun x : X => g • x)=μ) (e : ℕ → G) (he : Surjective e) :
    let L := {x | physicalOddBalancedOrbit (G:=G) E x}
    μ L ≤ physicalEdgeValue G μ E ∧
      (∫⁻ x in L, (physicalOrbitCount e x)⁻¹ ∂μ) ≤ (3 : ℝ≥0∞)⁻¹ * μ L := by
  intro L
  obtain ⟨m,hm,hI,hO,hLeg,C,mC,hCA,hInv,hTerm⟩ :=
    countable_pmp_terminal_multipartite_matching μ x₀ E mE hAct hPres
  obtain ⟨f,hf,_,hfO,hfLeg,hSuc⟩ :=
    global_borel_triangle_patch μ E mE hAct hPres m hm.measurable hI hO hLeg C mC hTerm
  let U := triangleRootSet (G:=G) E m C
  let S := {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y}
  have mS : MeasurableSet S :=
    triangle_saturation_borel U (triangleRootSet_borel E m hm.measurable mE C mC hAct) hAct
  let O := {x : X | physicalOrbitCount e x≠⊤}
  have mO : MeasurableSet O :=
    (physicalOrbitCount_measurable e hAct (measurableSet_singleton _)).compl
  have heq : L =ᵐ[μ] O ∩ S := by
    filter_upwards [hCA] with x hx
    exact propext (physical_odd_balanced_iff_finite_triangle_saturation E e he m hI hO hLeg
      C hInv x hx (hTerm x hx))
  have mL : NullMeasurableSet L μ := ⟨O∩S,mO.inter mS,heq⟩
  have hCover : ∀ᵐ x ∂μ, x∈L → ¬E.r x (f x) := by
    filter_upwards [heq] with x h hx
    obtain ⟨y,hy,hxy⟩ := (show x∈O∩S from h ▸ hx).2
    apply hfLeg x ((hSuc x).2 ?_)
    by_cases hx' : m x=x
    · have hyx := triangle_root_unique_in_orbit E m C hTerm hy (physicalOrbit_symm hxy) hx'
      exact Or.inr (hyx ▸ hy)
    · exact Or.inl hx'
  obtain ⟨q,hq₁,hq₂,hq,hmass⟩ := orbit_member_success_graph μ E mE f hf hfO hAct
  constructor
  · have hd : q univ≤physicalEdgeValue G μ E :=
      le_iSup (fun q : {q : Measure (X × X) // q.fst≤μ ∧ q.snd≤μ ∧
        ∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2} => q.1 univ) ⟨q,hq₁,hq₂,hq⟩
    have haux : μ L≤violationScore μ E f := measure_mono_ae hCover
    rw [← hmass] at haux
    exact haux.trans hd
  · calc
      (∫⁻ x in L, (physicalOrbitCount e x)⁻¹ ∂μ)
          ≤ ∫⁻ _ in L, (3 : ℝ≥0∞)⁻¹ ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem₀ mL] with x hx
            apply ENNReal.inv_le_inv.mpr
            rw [orbitCount_eq_physical_encard e he x]
            exact_mod_cast odd_balanced_orbit_card_ge_three (G:=G) hx
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

end CountableRatio

section Global
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X]

set_option maxHeartbeats 3200000 in
theorem printed_spatial_action_odd_correction (μ : Measure X) [IsProbabilityMeasure μ]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    let L := {x | physicalOddBalancedOrbit (G:=G) E x}
    let c := ∫⁻ x in L, ((({y | PhysicalOrbit (G:=G) x y} : Set X).encard : ℝ≥0∞))⁻¹ ∂μ
    ∃ f m : X → X, MeasurePreserving f μ μ ∧ MeasurePreserving m μ μ ∧
      (∀ x, (f^[6]) x=x) ∧ Involutive m ∧
      (∀ x, PhysicalOrbit (G:=G) x (f x)) ∧ (∀ x, PhysicalOrbit (G:=G) x (m x)) ∧
      violationScore μ E f = physicalEdgeValue G μ E ∧
      violationScore μ E m + c = physicalEdgeValue G μ E ∧
      (∀ t : X → X, MeasurePreserving t μ μ →
        (∀ x, PhysicalOrbit (G:=G) x (t x)) → violationScore μ E t ≤ violationScore μ E f) ∧
      (∀ t : X → X, MeasurePreserving t μ μ → Involutive t →
        (∀ x, PhysicalOrbit (G:=G) x (t x)) → violationScore μ E t ≤ violationScore μ E m) ∧
      (2/3 : ℝ) * (violationScore μ E f).toReal ≤ (violationScore μ E m).toReal ∧
      ((∀ x : X, ({y | PhysicalOrbit (G:=G) x y} : Set X).encard = 3) →
        (∀ x y : X, E.r x y ↔ x=y) →
        (violationScore μ E m).toReal = (2/3 : ℝ) * (violationScore μ E f).toReal) := by
  classical
  intro L c
  have nx : Nonempty X := by
    by_contra h
    have hu : (univ : Set X)=∅ := eq_empty_iff_forall_notMem.2 fun x _ => h ⟨x⟩
    exact one_ne_zero (show (1 : ℝ≥0∞) = 0 by rw [← measure_univ (μ:=μ),hu,measure_empty])
  let x₀ := Classical.choice nx
  let D := countableOrbitSet (G:=G) (X:=X)
  let N := Dᶜ
  have mD : MeasurableSet D := measurableSet_countableOrbitSet mAct
  have mN : MeasurableSet N := mD.compl
  have invD (g : G) (x : X) : g • x∈D ↔ x∈D := countableOrbitSet_invariant g x
  have invN (g : G) (x : X) : g • x∈N ↔ x∈N := not_congr (invD g x)
  let μD := μ.restrict D
  let μN := μ.restrict N
  have hDiffuse (x : X) (hx : x∈N) : ¬ IsOpen (MulAction.stabilizer G x : Set G) :=
    fun hs => hx (orbit_countable_of_open_stabilizer x hs)
  have hPresD (g : G) : MeasurePreserving (fun x : X => g • x) μD μD :=
    measurePreserving_restrict_invariant (hμ g) mD (invD g)
  have hPresN (g : G) : MeasurePreserving (fun x : X => g • x) μN μN :=
    measurePreserving_restrict_invariant (hμ g) mN (invN g)
  obtain ⟨r,hr,hi,hrO,hRu⟩ := diffuse_odd_action_involution_optimum mAct μN hPresN
    mN hDiffuse (ae_restrict_mem mN) E mE
  obtain ⟨Γ,_,_,φ,hφ⟩ := dense_countable_translator_hom (G:=G)
  let _ : MulAction Γ X := MulAction.compHom X φ
  obtain ⟨e,he⟩ := exists_surjective_nat Γ
  have mΓ (g : Γ) : Measurable (fun x : X => g • x) := (hμ (φ g)).measurable
  have hΓ (g : Γ) : μD.map (fun x : X => g • x)=μD := (hPresD (φ g)).map_eq
  have liftΓ {x y : X} : PhysicalOrbit (G:=Γ) x y → PhysicalOrbit (G:=G) x y :=
    fun ⟨g,h⟩ => ⟨φ g,h⟩
  have descΓ (x y : X) (hx : x∈D) :
      PhysicalOrbit (G:=G) x y → PhysicalOrbit (G:=Γ) x y := by
    rintro ⟨g,hg⟩
    have hMeas : Measurable (fun p : G => p • x) :=
      mAct.comp (measurable_id.prodMk measurable_const)
    obtain ⟨a,_,ha⟩ := (open_displacement_countable_translators φ hφ x y hx hMeas univ
      isOpen_univ).mp ⟨g,mem_univ _,hg.symm⟩
    exact ⟨a,ha.symm⟩
  obtain ⟨fD,mD',hfD,hmD,hf₆,hm₂,hfO,hmO,hfV,hmV,_,hmMax⟩ :=
    countable_odd_both_optima_and_exact_correction μD x₀ E mE mΓ hΓ e he
  let f := fun x => if x∈D then fD x else r x
  let m := fun x => if x∈D then mD' x else r x
  obtain ⟨hfp,hfScore⟩ := paste_pmp_pieces μ mD hfD hr E mE
  obtain ⟨hmp,hmScore⟩ := paste_pmp_pieces μ mD hmD hr E mE
  have hfO' (x : X) : PhysicalOrbit (G:=G) x (f x) := by
    by_cases hx : x∈D
    · rw [show f x=fD x from ite_eq_left hx]
      exact liftΓ (hfO x)
    · rw [show f x=r x from ite_eq_right hx]
      exact hrO x
  have hmO' (x : X) : PhysicalOrbit (G:=G) x (m x) := by
    by_cases hx : x∈D
    · rw [show m x=mD' x from ite_eq_left hx]
      exact liftΓ (hmO x)
    · rw [show m x=r x from ite_eq_right hx]
      exact hrO x
  have hInvG {u : X → X} (hu : ∀ x, PhysicalOrbit (G:=G) x (u x))
      (x : X) : u x∈D ↔ x∈D := by
    obtain ⟨g,hg⟩ := hu x
    rw [hg]
    exact invD g x
  have hfPow (x : X) : (f^[6]) x=x := by
    by_cases hx : x∈D
    · exact (iterate_agrees_on_piece (D:=D) (f:=f) (g:=fD)
        (fun _ hh => ite_eq_left hh) (fun x hh => (hInvG (fun y => liftΓ (hfO y)) x).2 hh)
        6 x hx).trans (hf₆ x)
    · exact (iterate_agrees_on_piece (D:=N) (f:=f) (g:=r)
        (fun _ hh => ite_eq_right hh) (fun x hh => (not_congr (hInvG hrO x)).2 hh)
        6 x hx).trans (iterate_even_of_involutive hi 3 x)
  have hmInv : Involutive m := by
    intro x
    by_cases hx : x∈D
    · have hy := (hInvG (fun y => liftΓ (hmO y)) x).2 hx
      change (if m x∈D then mD' (m x) else r (m x))=x
      rw [show m x=mD' x from ite_eq_left hx,ite_eq_left hy,hm₂]
    · have hy := (not_congr (hInvG hrO x)).2 hx
      change (if m x∈D then mD' (m x) else r (m x))=x
      rw [show m x=r x from ite_eq_right hx,ite_eq_right hy,hi]
  have hfopt (q : Measure (X×X)) (h₁ : q.fst≤μ) (h₂ : q.snd≤μ)
      (hq : ∀ᵐ p ∂q, p ∈ actionOddEdges (G:=G) E) : q univ ≤ violationScore μ E f := by
    let qD := q.restrict (Prod.fst ⁻¹' D)
    let qN := q.restrict (Prod.fst ⁻¹' N)
    obtain ⟨a₁,a₂,hd⟩ := subplan_restrict_on_orbit_piece μ D mD invD q h₁ h₂ E hq
    obtain ⟨b₁,b₂,hn⟩ := subplan_restrict_on_orbit_piece μ N mN invN q h₁ h₂ E hq
    have hQΓ : ∀ᵐ z ∂qD, orbitMultipartiteEdge (G:=Γ) E z.1 z.2 :=
      hd.mono (fun z h => ⟨descΓ _ _ h.2 h.1.1,h.1.2⟩)
    have hdB : qD univ≤physicalEdgeValue Γ μD E :=
      le_iSup (fun q : {q : Measure (X × X) // q.fst≤μD ∧ q.snd≤μD ∧
        ∀ᵐ z ∂q, orbitMultipartiteEdge (G:=Γ) E z.1 z.2} => q.1 univ) ⟨qD,a₁,a₂,hQΓ⟩
    have hde : q=qD+qN := (Measure.restrict_add_restrict_compl (measurable_fst mD)).symm
    change violationScore μ E f = _ at hfScore
    rw [hde,Measure.add_apply,hfScore]
    exact add_le_add (hdB.trans_eq hfV.symm) (hRu qN b₁ b₂ (hn.mono (fun _ h => h.1)))
  have hfEq : violationScore μ E f=physicalEdgeValue G μ E := by
    obtain ⟨q,h₁,h₂,hq,heq⟩ := graph_bound_for_actual_action μ E mE f hfp hfO'
    apply le_antisymm
    · rw [← heq]
      exact le_iSup (fun q : {q : Measure (X × X) // q.fst≤μ ∧ q.snd≤μ ∧
        ∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2} => q.1 univ) ⟨q,h₁,h₂,hq⟩
    · exact iSup_le (fun q => hfopt q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hOeq (x : X) (hx : x∈D) :
      {y | PhysicalOrbit (G:=Γ) x y} = {y | PhysicalOrbit (G:=G) x y} :=
    ext fun y => ⟨liftΓ,descΓ x y hx⟩
  have Lsub : L ⊆ D := by
    intro x hx
    obtain ⟨k,hk,_⟩ := hx
    have hfin : ({y | PhysicalOrbit (G:=G) x y} : Set X).Finite :=
      encard_ne_top_iff.mp (fun h => ENat.natCast_ne_top _ (hk.symm.trans h))
    change (range (fun g : G => g • x)).Countable
    apply hfin.countable.mono
    rintro _ ⟨g,rfl⟩
    exact ⟨g,rfl⟩
  let LΓ := {x | physicalOddBalancedOrbit (G:=Γ) E x}
  have hLF : L = LΓ ∩ D := by
    ext x
    have hTie (hx : x∈D) : x∈LΓ ↔ x∈L := by
      have eq (y : X) : PhysicalOrbit (G:=Γ) x y ↔ PhysicalOrbit (G:=G) x y :=
        ⟨liftΓ,descΓ x y hx⟩
      simp only [LΓ,L,mem_ofPred_eq,physicalOddBalancedOrbit,eq]
    exact ⟨fun h => ⟨(hTie (Lsub h)).2 h,Lsub h⟩,fun h => (hTie h.2).1 h.1⟩
  have hC : c = ∫⁻ x in LΓ, (physicalOrbitCount e x)⁻¹ ∂μD := by
    change (∫⁻ x in L, ((({y | PhysicalOrbit (G:=G) x y} : Set X).encard : ℝ≥0∞))⁻¹ ∂μ) =
      (∫⁻ x in LΓ, (physicalOrbitCount e x)⁻¹ ∂μ.restrict D)
    rw [Measure.restrict_restrict' mD,← hLF]
    apply lintegral_congr_ae
    have ht : μ.restrict L ≤ μ.restrict D := Measure.restrict_mono Lsub le_rfl
    filter_upwards [(Measure.absolutelyContinuous_of_le ht).ae_le (ae_restrict_mem mD)] with x hx
    rw [orbitCount_eq_physical_encard e he x,hOeq x hx]
  have hmEq : violationScore μ E m+c=physicalEdgeValue G μ E := by
    rw [← hfEq,hfScore,hmScore,hC,add_assoc,add_comm (violationScore μN E r),← add_assoc,hmV,hfV]

  have hLM : μ L = μD LΓ := by
    rw [show μD=μ.restrict D from rfl,Measure.restrict_apply' mD,← hLF]
  obtain ⟨hMΓ,hCΓ⟩ := countable_odd_balance_mass_and_reciprocal μD x₀ E mE mΓ hΓ e he
  have hM : μ L ≤ physicalEdgeValue G μ E :=
    (hLM ▸ hMΓ).trans ((hfV.symm).trans_le ((le_add_right le_rfl).trans_eq (hfScore.symm.trans hfEq)))
  have hcb : c≤(3 : ℝ≥0∞)⁻¹ * physicalEdgeValue G μ E := by
    rw [hC]
    refine hCΓ.trans ?_
    rw [← hLM]
    gcongr
  have hbfin : physicalEdgeValue G μ E ≠ ⊤ := hfEq ▸ measure_ne_top μ _
  have hmfin : violationScore μ E m ≠ ⊤ := measure_ne_top μ _
  have hcfin : c ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hbfin) hcb
  have hEqR : (violationScore μ E m).toReal + c.toReal =
      (physicalEdgeValue G μ E).toReal := by
    rw [← ENNReal.toReal_add hmfin hcfin,hmEq]
  have hbR : c.toReal ≤ (1/3 : ℝ) * (physicalEdgeValue G μ E).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hbfin) hcb
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div] using h
  have hRatio : (2/3 : ℝ) * (violationScore μ E f).toReal ≤ (violationScore μ E m).toReal := by
    rw [hfEq]
    linarith
  have hSharp (hThree : ∀ x : X, ({y | PhysicalOrbit (G:=G) x y} : Set X).encard=3)
      (hEeq : ∀ x y : X, E.r x y ↔ x=y) :
      (violationScore μ E m).toReal = (2/3 : ℝ) * (violationScore μ E f).toReal := by
    have hLall : L=univ := by
      apply eq_univ_of_forall
      intro x
      refine ⟨1,(by simpa using hThree x),?_⟩
      intro y hy
      have eq : {z | PhysicalOrbit (G:=G) x z ∧ E.r y z} = ({y} : Set X) := by
        ext z
        simp only [mem_ofPred_eq,mem_singleton_iff,hEeq]
        exact ⟨fun h => h.2.symm,fun h => ⟨h.symm ▸ hy,h.symm⟩⟩
      rw [eq]
      simp
    have hB : physicalEdgeValue G μ E=1 := by
      apply le_antisymm
      · rw [← hfEq,← measure_univ (μ:=μ)]
        exact measure_mono (subset_univ _)
      · simpa [hLall] using hM
    have hCR : c.toReal=1/3 := by
      have hc' : c=(3 : ℝ≥0∞)⁻¹ := by
        change (∫⁻ x in L, ((({y | PhysicalOrbit (G:=G) x y} : Set X).encard : ℝ≥0∞))⁻¹ ∂μ) = _
        simp only [hLall,Measure.restrict_univ,hThree,ENat.toENNReal_ofNat,lintegral_const,measure_univ,mul_one]
      rw [hc',ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div]
    rw [hfEq,hB,ENNReal.toReal_one]
    rw [hB,ENNReal.toReal_one,hCR] at hEqR
    linarith
  refine ⟨f,m,hfp,hmp,hfPow,hmInv,hfO',hmO',hfEq,hmEq,?_,?_,hRatio,hSharp⟩
  · intro t ht hTO
    obtain ⟨q,h₁,h₂,hq,he⟩ := graph_bound_for_actual_action μ E mE t ht hTO
    exact he ▸ hfopt q h₁ h₂ hq
  · intro t ht hT₂ hTO
    let tD (x : X) := if x∈D then t x else x
    have hTDp := measurePreserving_restrict_invariant ht mD (hInvG hTO)
    have hTNp := measurePreserving_restrict_invariant ht mN (fun x => not_congr (hInvG hTO x))
    have hTDae : tD =ᵐ[μD] t := (ae_restrict_mem mD).mono (fun _ hx => ite_eq_left hx)
    have hTD : MeasurePreserving tD μD μD :=
      ⟨ht.measurable.ite mD measurable_id,(Measure.map_congr hTDae).trans hTDp.map_eq⟩
    have hTDi : Involutive tD := by
      intro x
      by_cases hx : x∈D
      · have hy := (hInvG hTO x).2 hx
        simp only [tD,ite_eq_left hx,ite_eq_left hy,hT₂ x]
      · simp [tD,hx]
    have hTDO (x : X) : PhysicalOrbit (G:=Γ) x (tD x) := by
      by_cases hx : x∈D
      · rw [show tD x=t x from ite_eq_left hx]
        exact descΓ _ _ hx (hTO x)
      · rw [show tD x=x from ite_eq_right hx]
        exact physicalOrbit_refl _
    have hsD : violationScore μD E tD=violationScore μD E t := by
      apply measure_congr
      exact hTDae.mono fun x hx => by change (¬ E.r x (tD x))=(¬ E.r x (t x)); rw [hx]
    have hs : violationScore μ E t = violationScore μD E t + violationScore μN E t := by
      change μ {x | ¬ E.r x (t x)} = _
      conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ:=μ) mD]
      rw [Measure.add_apply]
      rfl
    obtain ⟨q,h₁,h₂,hq,hqs⟩ := graph_bound_for_actual_action μN E mE t hTNp hTO
    rw [hs,hmScore,← hsD,← hqs]
    exact add_le_add (hmMax tD hTD hTDi hTDO) (hRu q h₁ h₂ hq)

#print axioms printed_spatial_action_odd_correction
end Global

end InvariantsUniversality.Transport.OddDiffuse
