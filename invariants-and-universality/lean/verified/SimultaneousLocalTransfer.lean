
module
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace InvariantsUniversality.Transport.Transfer

private theorem transport_pullback_density {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    {μ : Measure A} {ν : Measure U} {f : A → U} (hF : MeasurePreserving f μ ν)
    {d : U → ℝ≥0∞} (hd : Measurable d) :
    MeasurePreserving f (μ.withDensity (d ∘ f)) (ν.withDensity d) := by
  refine ⟨hF.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hF.measurable hs,withDensity_apply _ (hF.measurable hs),
    withDensity_apply _ hs]
  exact hF.setLIntegral_comp_preimage hs hd

private theorem recover_unweighted_transport {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    {μ : Measure A} {ν : Measure U} {f : A → U} {u : A → ℝ≥0∞} {v : U → ℝ≥0∞}
    (h : MeasurePreserving f (μ.withDensity u) (ν.withDensity v))
    (hu : Measurable u) (hv : Measurable v)
    (huz : ∀ᵐ a ∂μ, u a ≠ 0) (hut : ∀ᵐ a ∂μ, u a ≠ ⊤)
    (hvz : ∀ᵐ a ∂ν, v a ≠ 0) (hvt : ∀ᵐ a ∂ν, v a ≠ ⊤)
    (hRead : (v ∘ f) =ᵐ[μ.withDensity u] u) :
    MeasurePreserving f μ ν := by
  have hP := transport_pullback_density h hv.inv
  have he : (fun a => (v (f a))⁻¹) =ᵐ[μ.withDensity u] (fun a => (u a)⁻¹) :=
    hRead.mono (fun a ha => congrArg Inv.inv ha)
  change MeasurePreserving f ((μ.withDensity u).withDensity (fun a => (v (f a))⁻¹))
    ((ν.withDensity v).withDensity (fun a => (v a)⁻¹)) at hP
  rw [withDensity_congr_ae he,withDensity_inv_same hu huz hut,withDensity_inv_same hv hvz hvt] at hP
  exact hP

private theorem inverse_mp_of_left_inverse {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    {μ : Measure A} {ν : Measure U} {f : A → U} {g : U → A}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g)
    (h : ∀ᵐ a ∂μ, g (f a)=a) : MeasurePreserving g ν μ := by
  refine ⟨hg,?_⟩
  rw [← hf.map_eq,Measure.map_map hg hf.measurable]
  exact (Measure.map_congr h).trans Measure.map_id

set_option maxHeartbeats 3800000 in
/-- Finite-base transfer applied once after changing to an equivalent
finite base measure. Undo the same density by the common preserved base
label, so the resulting isomorphism preserves the literal σ-finite laws. -/
theorem transfer_preserving_visible_inequivalences_sigmaFinite {A X I K W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [Finite I] [Finite K]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (η : Measure A) [SigmaFinite η] (ρ : Measure W) [SigmaFinite ρ]
    {Y : W → A × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {c : A × Stream → ℕ} (mc : Measurable c)
    {read : A × Stream → X} (mr : Measurable read)
    {p : I → X → X} (mp : ∀ i, Measurable (p i))
    {E : K → Set (X × X)} (mE : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, Equivalence (fun x y => (x,y) ∈ E j))
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Areq : ℕ → Set (A × Stream)) (mA : ∀ i, MeasurableSet (Areq i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Areq (ℓ w))
    (κ : ℕ → Measure ((W × Stream) × (W × Stream))) [∀ i, SFinite (κ i)]
    (κ₁ : ℕ → Measure (W × Stream)) [∀ i, SFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ ρ.prod (fair ℕ) ∧ (κ i).snd ≪ ρ.prod (fair ℕ))
    (hk₁ : ∀ i, κ₁ i ≪ ρ.prod (fair ℕ))
    (i₀ i₁ iSingle : ℕ → I) (e eSingle : ℕ → K)
    (fixed : ℕ → W × Stream → X) (mFix : ∀ n, Measurable (fixed n))
    (O : ℕ → Set ((A × Stream) × (A × Stream))) (mO : ∀ n, MeasurableSet (O n))
    (hO : ∀ n a b, (((fair ℕ).map (Prod.mk a)).prod ((fair ℕ).map (Prod.mk b))) (O n) = 0) :
    ∃ J : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)),
      (∀ᵐ x ∂ρ.prod (fair ℕ), (J.toFun x).1 = (Y x.1).1 ∧
        c (J.toFun x) = c (Y x.1) ∧ J.toFun x ∈ Areq (ℓ x.1)) ∧
      (∀ n, ∀ᵐ w ∂κ n, w.1 ≠ w.2 →
        ((p (i₀ n) (read (Y w.1.1)),p (i₁ n) (read (Y w.2.1))) ∉ E (e n) →
          (p (i₀ n) (read (J.toFun w.1)),p (i₁ n) (read (J.toFun w.2))) ∉ E (e n)) ∧
        (J.toFun w.1,J.toFun w.2) ∉ O n) ∧
      (∀ n, ∀ᵐ x ∂κ₁ n, (p (iSingle n) (read (Y x.1)),fixed n x) ∉ E (eSingle n) →
        (p (iSingle n) (read (J.toFun x)),fixed n x) ∉ E (eSingle n)) := by
  obtain ⟨ηF,hFin,hA,hB⟩ := exists_isFiniteMeasure_absolutelyContinuous η
  let _ : IsFiniteMeasure ηF := hFin
  let d := ηF.rnDeriv η
  have md : Measurable d := Measure.measurable_rnDeriv ηF η
  have hd₀ : ∀ᵐ a ∂η, d a ≠ 0 :=
    (Measure.rnDeriv_pos' hA).mono (fun _ h => ne_of_gt h)
  have hdT : ∀ᵐ a ∂η, d a ≠ ⊤ :=
    (Measure.rnDeriv_lt_top ηF η).mono (fun _ h => ne_of_lt h)
  have hη : η.withDensity d=ηF := Measure.withDensity_rnDeriv_eq _ _ hB
  let o (w : W) := d (Y w).1
  let v (z : A × Stream) := d z.1
  let u (a : W × Stream) := o a.1
  have mv : Measurable v := md.comp measurable_fst
  have mo : Measurable o := mv.comp hY.measurable
  have mu' : Measurable u := mo.comp measurable_fst
  let ρF := ρ.withDensity o
  have hFirst : MeasurePreserving Prod.fst (η.prod (fair ℕ)) η := ⟨measurable_fst,by
    rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hFst : MeasurePreserving Prod.fst (ρ.prod (fair ℕ)) ρ := ⟨measurable_fst,by
    rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hvz : ∀ᵐ z ∂η.prod (fair ℕ), v z≠0 := ae_transport_preserving (P:=fun a => d a≠0) hFirst hd₀
  have hvT : ∀ᵐ z ∂η.prod (fair ℕ), v z≠⊤ := ae_transport_preserving (P:=fun a => d a≠⊤) hFirst hdT
  have huz : ∀ᵐ a ∂ρ.prod (fair ℕ), u a≠0 := ae_transport_preserving
    (P:=fun z => v z≠0) (hY.comp hFst) hvz
  have huT : ∀ᵐ a ∂ρ.prod (fair ℕ), u a≠⊤ := ae_transport_preserving
    (P:=fun z => v z≠⊤) (hY.comp hFst) hvT
  have hνF : (η.prod (fair ℕ)).withDensity v=ηF.prod (fair ℕ) := by
    rw [← prod_withDensity_left md,hη]
  have hρF : (ρ.prod (fair ℕ)).withDensity u=ρF.prod (fair ℕ) := by
    rw [← prod_withDensity_left mo]
  have hYP := transport_pullback_density hY mv
  change MeasurePreserving Y ρF ((η.prod (fair ℕ)).withDensity v) at hYP
  rw [hνF] at hYP
  let _ : IsFiniteMeasure ρF := ⟨by
    have h := hYP.map_eq
    have he := congrArg (fun q : Measure (A × Stream) => q univ) h
    rw [Measure.map_apply hYP.measurable MeasurableSet.univ,preimage_univ] at he
    exact he ▸ measure_lt_top _ _⟩
  have hReqF : ∀ᵐ w ∂ρF, Y w ∈ Areq (ℓ w) :=
    (withDensity_absolutelyContinuous _ _).ae_le hReq
  have hAC : ρ.prod (fair ℕ) ≪ ρF.prod (fair ℕ) := hρF ▸
    withDensity_absolutelyContinuous' mu'.aemeasurable huz
  obtain ⟨J,hCommon,hPair,hOne⟩ := transfer_preserving_visible_inequivalences
    ηF ρF hYP mc mr mp mE hE mℓ Areq mA hReqF κ κ₁
    (fun i => ⟨(hk i).1.trans hAC,(hk i).2.trans hAC⟩) (fun i => (hk₁ i).trans hAC)
    i₀ i₁ iSingle e eSingle fixed mFix O mO hO
  have hRead : (v ∘ J.toFun) =ᵐ[(ρ.prod (fair ℕ)).withDensity u] u := by
    rw [hρF]
    filter_upwards [hCommon] with x hx
    change d (J.toFun x).1 = d (Y x.1).1
    rw [hx.1]
  have hP : MeasurePreserving J.toFun ((ρ.prod (fair ℕ)).withDensity u)
      ((η.prod (fair ℕ)).withDensity v) := by rw [hρF,hνF]; exact J.preserving
  have hOld := recover_unweighted_transport hP mu' mv huz huT hvz hvT hRead
  have hRightAC : η.prod (fair ℕ) ≪ ηF.prod (fair ℕ) := hνF ▸
    withDensity_absolutelyContinuous' mv.aemeasurable hvz
  have hLeft := hAC.ae_le J.leftInv
  have hRight := hRightAC.ae_le J.rightInv
  let K' : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)) :=
    ⟨J.toFun,J.invFun,hOld,inverse_mp_of_left_inverse hOld J.invPreserving.measurable hLeft,hLeft,hRight⟩
  exact ⟨K',hAC.ae_le hCommon,hPair,hOne⟩

#print axioms transfer_preserving_visible_inequivalences_sigmaFinite

set_option maxHeartbeats 2600000 in
/-- All finite map/equivalence tests and all countably many forbidden
relations simultaneously on every physical pair law. No nonemptiness
assumption on the finite test alphabets; dummy tests do not change data. -/
theorem transfer_all_visible_tests_sigmaFinite {A X I K W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [Finite I] [Finite K]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (η : Measure A) [SigmaFinite η] (ρ : Measure W) [SigmaFinite ρ]
    {Y : W → A × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {c : A × Stream → ℕ} (mc : Measurable c)
    {read : A × Stream → X} (mr : Measurable read)
    {p : I → X → X} (mp : ∀ i, Measurable (p i))
    {E : K → Set (X × X)} (mE : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, Equivalence (fun x y => (x,y) ∈ E j))
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Areq : ℕ → Set (A × Stream)) (mA : ∀ i, MeasurableSet (Areq i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Areq (ℓ w))
    (κ : ℕ → Measure ((W × Stream) × (W × Stream))) [∀ i, SFinite (κ i)]
    (κ₁ : ℕ → Measure (W × Stream)) [∀ i, SFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ ρ.prod (fair ℕ) ∧ (κ i).snd ≪ ρ.prod (fair ℕ))
    (hk₁ : ∀ i, κ₁ i ≪ ρ.prod (fair ℕ))
    (fixed : ℕ → W × Stream → X) (mFix : ∀ n, Measurable (fixed n))
    (O : ℕ → Set ((A × Stream) × (A × Stream))) (mO : ∀ n, MeasurableSet (O n))
    (hO : ∀ n a b, (((fair ℕ).map (Prod.mk a)).prod ((fair ℕ).map (Prod.mk b))) (O n) = 0) :
    ∃ J : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)),
      (∀ᵐ x ∂ρ.prod (fair ℕ), (J.toFun x).1 = (Y x.1).1 ∧
        c (J.toFun x) = c (Y x.1) ∧ J.toFun x ∈ Areq (ℓ x.1)) ∧
      (∀ n, ∀ᵐ w ∂κ n, w.1 ≠ w.2 →
        (∀ i j k, ((p i (read (Y w.1.1)),p j (read (Y w.2.1))) ∉ E k →
          (p i (read (J.toFun w.1)),p j (read (J.toFun w.2))) ∉ E k)) ∧
        ∀ h, (J.toFun w.1,J.toFun w.2) ∉ O h) ∧
      (∀ n, ∀ᵐ x ∂κ₁ n, ∀ i k, (p i (read (Y x.1)),fixed n x) ∉ E k →
        (p i (read (J.toFun x)),fixed n x) ∉ E k) := by
  let p' : Option I → X → X := fun i => i.elim id p
  let E' : Option K → Set (X×X) := fun k => k.elim univ E
  have mp' (i : Option I) : Measurable (p' i) := by
    cases i with | none => exact measurable_id | some i => exact mp i
  have mE' (k : Option K) : MeasurableSet (E' k) := by
    cases k with | none => exact MeasurableSet.univ | some k => exact mE k
  have hE' (k : Option K) : Equivalence (fun x y => (x,y)∈E' k) := by
    cases k with
    | none => exact ⟨fun _ => mem_univ _,fun _ => mem_univ _,fun _ _ => mem_univ _⟩
    | some k => exact hE k
  obtain ⟨a,ha⟩ := exists_surjective_nat (ℕ × Option I × Option I × Option K × ℕ)
  obtain ⟨b,hb⟩ := exists_surjective_nat (ℕ × Option I × Option K)
  let κ' (n : ℕ) := κ (a n).1
  let κ₁' (n : ℕ) := κ₁ (b n).1
  let _ (n : ℕ) : SFinite (κ' n) := inferInstanceAs (SFinite (κ (a n).1))
  let _ (n : ℕ) : SFinite (κ₁' n) := inferInstanceAs (SFinite (κ₁ (b n).1))
  obtain ⟨J,hRead,hPair,hSingle⟩ := transfer_preserving_visible_inequivalences_sigmaFinite
    η ρ hY mc mr mp' mE' hE' mℓ Areq mA hReq κ' κ₁'
    (fun n => hk (a n).1) (fun n => hk₁ (b n).1)
    (fun n => (a n).2.1) (fun n => (a n).2.2.1) (fun n => (b n).2.1)
    (fun n => (a n).2.2.2.1) (fun n => (b n).2.2)
    (fun n => fixed (b n).1) (fun n => mFix (b n).1)
    (fun n => O (a n).2.2.2.2) (fun n => mO (a n).2.2.2.2)
    (fun n x y => hO (a n).2.2.2.2 x y)
  refine ⟨J,hRead,?_,?_⟩
  · intro n
    have h1 (i j : I) (k : K) : ∀ᵐ w ∂κ n, w.1 ≠ w.2 →
        (p i (read (Y w.1.1)),p j (read (Y w.2.1))) ∉ E k →
          (p i (read (J.toFun w.1)),p j (read (J.toFun w.2))) ∉ E k := by
      obtain ⟨r,hr⟩ := ha (n,some i,some j,some k,0)
      have h := hPair r
      change ∀ᵐ w ∂κ (a r).1, _ at h
      rw [hr] at h
      exact h.mono (fun _ hz hne => (hz hne).1)
    have h2 (h : ℕ) : ∀ᵐ w ∂κ n, w.1 ≠ w.2 → (J.toFun w.1,J.toFun w.2) ∉ O h := by
      obtain ⟨r,hr⟩ := ha (n,none,none,none,h)
      have H := hPair r
      change ∀ᵐ w ∂κ (a r).1, _ at H
      rw [hr] at H
      exact H.mono (fun _ hz hne => (hz hne).2)
    have H1 := ae_all_iff.2 (fun i : I => ae_all_iff.2 (fun j : I => ae_all_iff.2 (h1 i j)))
    have H2 := ae_all_iff.2 h2
    filter_upwards [H1,H2] with w hw hW hne
    exact ⟨fun i j k => hw i j k hne,fun h => hW h hne⟩
  · intro n
    have h1 (i : I) (k : K) : ∀ᵐ x ∂κ₁ n, (p i (read (Y x.1)),fixed n x) ∉ E k →
      (p i (read (J.toFun x)),fixed n x) ∉ E k := by
      obtain ⟨r,hr⟩ := hb (n,some i,some k)
      have h := hSingle r
      change ∀ᵐ x ∂κ₁ (b r).1, _ at h
      rw [hr] at h
      exact h
    exact ae_all_iff.2 (fun i : I => ae_all_iff.2 (h1 i))

#print axioms transfer_all_visible_tests_sigmaFinite


/-- Mod-null isomorphism in physical coordinates. The forward map is
total and Borel; it is a Borel isomorphism between the indicated conull
Borel domain and its conull Borel image. This interface permits zero-law
cases with an empty source and a nonempty target. -/
def IsPhysicalConullIso {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (μ : Measure U) (ν : Measure X) (f : U → X) : Prop :=
  MeasurePreserving f μ ν ∧ ∃ D : Set U, MeasurableSet D ∧ (∀ᵐ a ∂μ, a∈D) ∧
    InjOn f D ∧ MeasurableSet (f '' D) ∧ (∀ᵐ x ∂ν, x∈f '' D)

private theorem TransferIso.isPhysicalConullIso {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [StandardBorelSpace U] [StandardBorelSpace X] {μ : Measure U} {ν : Measure X}
    (J : TransferIso μ ν) : IsPhysicalConullIso μ ν J.toFun := by
  let D := {a | J.invFun (J.toFun a)=a}
  have mD : MeasurableSet D :=
    measurableSet_eq_fun (J.invPreserving.measurable.comp J.preserving.measurable) measurable_id
  have hI : InjOn J.toFun D := fun a ha b hb h =>
    ha.symm.trans ((congrArg J.invFun h).trans hb)
  let _ : StandardBorelSpace D := mD.standardBorel
  have hemb : MeasurableEmbedding (D.domRestrict J.toFun) :=
    (J.preserving.measurable.comp measurable_subtype_coe).measurableEmbedding hI.injective
  have mm : MeasurableSet (J.toFun '' D) := by
    rw [← range_domRestrict]
    exact hemb.measurableSet_range
  exact ⟨J.preserving,D,mD,J.leftInv,hI,mm,J.rightInv.mono fun x hx =>
    ⟨J.invFun x,congrArg J.invFun hx,hx⟩⟩

set_option maxHeartbeats 4000000 in
/-- Physical form of simultaneous transfer with local requests. Each
retained base fibre uses its original fair conditional law, every
cross-piece test still uses its original pair law, and the returned
conull Borel isomorphism preserves the original absolute mass. -/
theorem printed_simultaneous_transfer_with_local_requests {A X I K W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace X] [StandardBorelSpace X]
    [Finite I] [Finite K]
    [MeasurableSpace W] [StandardBorelSpace W]
    (η : Measure A) [SigmaFinite η] (ρ : Measure W) [SigmaFinite ρ]
    (μ : Measure X) [SigmaFinite μ] (Chart : TransferIso (η.prod (fair ℕ)) μ)
    {Y : W → X} (hY : MeasurePreserving Y ρ μ)
    {c : X → ℕ} (mc : Measurable c)
    {p : I → X → X} (mp : ∀ i, Measurable (p i))
    {E : K → Set (X × X)} (mE : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, Equivalence (fun x y => (x,y) ∈ E j))
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Areq : ℕ → Set X) (mA : ∀ i, MeasurableSet (Areq i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Areq (ℓ w))
    (κ : ℕ → Measure ((W × Stream) × (W × Stream))) [∀ i, SigmaFinite (κ i)]
    (κ₁ : ℕ → Measure (W × Stream)) [∀ i, SigmaFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ ρ.prod (fair ℕ) ∧ (κ i).snd ≪ ρ.prod (fair ℕ))
    (hk₁ : ∀ i, κ₁ i ≪ ρ.prod (fair ℕ))
    (fixed : ℕ → W × Stream → X) (mFix : ∀ n, Measurable (fixed n))
    (O : ℕ → Set (X × X)) (mO : ∀ n, MeasurableSet (O n))
    (Ret : Set A) (mRet : MeasurableSet Ret) (hRet : ∀ᵐ a ∂η, a∈Ret)
    (hO : ∀ n a b, a∈Ret → b∈Ret →
      (((fair ℕ).map (fun u => Chart.toFun (a,u))).prod
        ((fair ℕ).map (fun u => Chart.toFun (b,u)))) (O n) = 0) :
    let q := Prod.fst ∘ Chart.invFun
    ∃ J : W × Stream → X, IsPhysicalConullIso (ρ.prod (fair ℕ)) μ J ∧
      (∀ᵐ a ∂ρ.prod (fair ℕ), (q (J a),c (J a)) = (q (Y a.1),c (Y a.1)) ∧ J a∈Areq (ℓ a.1)) ∧
      (∀ n, ∀ᵐ a ∂κ n, a.1 ≠ a.2 →
        (∀ i j k, ((p i (Y a.1.1),p j (Y a.2.1))) ∉ E k →
          (p i (J a.1),p j (J a.2)) ∉ E k) ∧
        ∀ h, (J a.1,J a.2) ∉ O h) ∧
      (∀ n, ∀ᵐ a ∂κ₁ n, ∀ i k, (p i (Y a.1),fixed n a) ∉ E k →
        (p i (J a),fixed n a) ∉ E k) := by
  classical
  intro q
  by_cases w0 : Nonempty W
  · let _ : Nonempty W := w0
    let _ : Nonempty A := ⟨(Chart.invFun (Y (Classical.choice w0))).1⟩
    let Y' := Chart.invFun ∘ Y
    have hY' : MeasurePreserving Y' ρ (η.prod (fair ℕ)) := Chart.invPreserving.comp hY
    have hOld : ∀ᵐ w ∂ρ, Chart.toFun (Y' w)=Y w :=
      ae_transport_preserving hY Chart.rightInv
    let A' (n : ℕ) := Chart.toFun ⁻¹' Areq n
    have mA' (n : ℕ) : MeasurableSet (A' n) := Chart.preserving.measurable (mA n)
    have hReq' : ∀ᵐ w ∂ρ, Y' w∈A' (ℓ w) := by
      filter_upwards [hReq,hOld] with w h1 h2
      change Chart.toFun (Y' w)∈Areq (ℓ w)
      rwa [h2]
    let Z := A × Stream
    let m (w : Z×Z) := (Chart.toFun w.1,Chart.toFun w.2)
    have mm : Measurable m := Chart.preserving.measurable.prodMap Chart.preserving.measurable
    let R : Set Z := Prod.fst ⁻¹' Ret
    have mR : MeasurableSet R := measurable_fst mRet
    let O' (n : ℕ) := (m ⁻¹' O n) ∩ R ×ˢ R
    have mO' (n : ℕ) : MeasurableSet (O' n) := (mm (mO n)).inter (mR.prod mR)
    have hO' (n : ℕ) (a b : A) :
        (((fair ℕ).map (Prod.mk a)).prod ((fair ℕ).map (Prod.mk b))) (O' n)=0 := by
      have ma : Measurable (Prod.mk a : Stream → Z) := measurable_const.prodMk measurable_id
      have mb : Measurable (Prod.mk b : Stream → Z) := measurable_const.prodMk measurable_id
      by_cases hab : a∈Ret ∧ b∈Ret
      · apply measure_mono_null (t:=m ⁻¹' O n) inter_subset_left
        rw [← Measure.map_apply mm (mO n)]
        change (((fair ℕ).map (Prod.mk a)).prod ((fair ℕ).map (Prod.mk b))).map
          (Prod.map Chart.toFun Chart.toFun) (O n)=0
        rw [← Measure.map_prod_map _ _ Chart.preserving.measurable Chart.preserving.measurable,
          Measure.map_map Chart.preserving.measurable ma,
          Measure.map_map Chart.preserving.measurable mb]
        exact hO n a b hab.1 hab.2
      · rw [Measure.map_prod_map _ _ ma mb,Measure.map_apply (ma.prodMap mb) (mO' n)]
        have he : (Prod.map (Prod.mk a) (Prod.mk b)) ⁻¹' O' n=∅ :=
          eq_empty_iff_forall_notMem.2 (fun z hz => hab ⟨hz.2.1,hz.2.2⟩)
        rw [he,measure_empty]
    obtain ⟨J,hC,hPair,hSingle⟩ := transfer_all_visible_tests_sigmaFinite η ρ hY'
      (mc.comp Chart.preserving.measurable) Chart.preserving.measurable mp mE hE mℓ A' mA' hReq'
      κ κ₁ hk hk₁ fixed mFix O' mO' hO'
    let T := J.trans Chart
    have hFirst : MeasurePreserving Prod.fst (ρ.prod (fair ℕ)) ρ := ⟨measurable_fst,by
      rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
    have hFirst' : MeasurePreserving Prod.fst (η.prod (fair ℕ)) η := ⟨measurable_fst,by
      rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
    have hOldA : ∀ᵐ a ∂ρ.prod (fair ℕ), Chart.toFun (Y' a.1)=Y a.1 :=
      ae_transport_preserving hFirst hOld
    have hChart : ∀ᵐ a ∂ρ.prod (fair ℕ), Chart.invFun (T.toFun a)=J.toFun a :=
      ae_transport_preserving J.preserving Chart.leftInv
    have hKeep : ∀ᵐ a ∂ρ.prod (fair ℕ), (J.toFun a).1∈Ret :=
      ae_transport_preserving (P:=fun a => a∈Ret) (hFirst'.comp J.preserving) hRet
    refine ⟨T.toFun,T.isPhysicalConullIso,?_,?_,?_⟩
    · filter_upwards [hC,hChart,hOldA] with a ha hb hc
      have hr : q (T.toFun a) = q (Y a.1) := by
        change (Chart.invFun (T.toFun a)).1 = (Y' a.1).1
        rw [hb,ha.1]
      have hcol : c (T.toFun a)=c (Y a.1) := ha.2.1.trans (congrArg c hc)
      exact ⟨Prod.ext hr hcol,ha.2.2⟩
    · intro n
      have hL := ae_of_ae_map measurable_fst.aemeasurable ((hk n).1.ae_le hOldA)
      have hR := ae_of_ae_map measurable_snd.aemeasurable ((hk n).2.ae_le hOldA)
      have kL := ae_of_ae_map measurable_fst.aemeasurable ((hk n).1.ae_le hKeep)
      have kR := ae_of_ae_map measurable_snd.aemeasurable ((hk n).2.ae_le hKeep)
      filter_upwards [hPair n,hL,hR,kL,kR] with a h' h1 h2 hk1 hk2 hne
      refine ⟨?_,?_⟩
      · intro i j k hh
        apply (h' hne).1 i j k
        rwa [h1,h2]
      · intro m hh
        exact (h' hne).2 m ⟨hh,hk1,hk2⟩
    · intro n
      filter_upwards [hSingle n,(hk₁ n).ae_le hOldA] with a ho hx i k hi
      apply ho i k
      rwa [hx]
  · have he : (univ : Set W)=∅ := eq_empty_iff_forall_notMem.2 (fun w _ => w0 ⟨w⟩)
    have hρ : ρ=0 := Measure.measure_univ_eq_zero.mp (by rw [he,measure_empty])
    have hμ : μ=0 := by rw [← hY.map_eq,hρ,Measure.map_zero]
    have hzero : ρ.prod (fair ℕ)=0 := by rw [hρ,Measure.zero_prod]
    have hκ (n : ℕ) : κ n=0 := by
      have hz : (κ n).fst univ=0 := (hk n).1 (by simp [hzero])
      rw [Measure.fst_univ] at hz
      exact Measure.measure_univ_eq_zero.mp hz
    have hκ₁ (n : ℕ) : κ₁ n=0 := by
      have hz := hk₁ n (s:=univ) (by simp [hzero])
      exact Measure.measure_univ_eq_zero.mp hz
    refine ⟨Y ∘ Prod.fst,?_,?_,?_,?_⟩
    · rw [hzero,hμ]
      refine ⟨⟨hY.measurable.comp measurable_fst,Measure.map_zero _⟩,∅,MeasurableSet.empty,
        by simp,injOn_empty _,by simp,by simp⟩
    · rw [hzero]; simp
    · intro n
      rw [hκ n]; simp
    · intro n
      rw [hκ₁ n]; simp

#print axioms printed_simultaneous_transfer_with_local_requests

end InvariantsUniversality.Transport.Transfer
