module

public import SKR102OriginalRootedTwoSpinTags
public import SKR102TwoTaggedDysonRows
public import SKSlabMeasure18

@[expose] public section


-- SKR102OriginalRootedTaggedCalendar.lean SHA256 6dd090582da490e24b5a3ed75214c8689178fa6e9a1ebff23d63d310c2e81c2b
noncomputable section
open Set Filter MeasureTheory Micro Finset
open scoped ENNReal BigOperators Classical

namespace SK.PhysicalRenewal.Mehl

/-- True first terminal spin, read from the actual original first tape;
independent of the calendar times once labels are fixed. -/
def r102FirstTagTerminal {n p : ℕ} (x : Cube n) (l : Fin p→Fin n) : Cube n :=
  fun j=>spinAfter (x j) (r102LabelHits l j)

theorem r102_first_tag_terminal_exact {n p : ℕ} (x : Cube n) (l : Fin p→Fin n)
    (d : Fin p→ℝ) : finish x p (r102LabeledTape p l d)=r102FirstTagTerminal x l := by
  funext j
  exact r102_labeled_finish_bit x l d j

private theorem r102_tag_cell_calendar_ae {p q : ℕ} (β s : ℝ) :
    ∀ᵐ d ∂r102TwoSlabAbsoluteMeasure p q β s,
      d.1∈strictAbsoluteCalendar p s ∧ d.2∈strictAbsoluteCalendar q (β-s) := by
  unfold r102TwoSlabAbsoluteMeasure
  exact (Measure.ae_prod_mem_iff_ae_ae_mem
    ((strictAbsoluteCalendar_measurable p s).prod (strictAbsoluteCalendar_measurable q (β-s)))).mpr
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (strictAbsoluteCalendar_measurable p s)] with x hx
      filter_upwards [ae_restrict_mem (μ:=volume) (strictAbsoluteCalendar_measurable q (β-s))] with y hy
      exact ⟨hx,hy⟩)

/-- Exact two rooted tags on the literal original normalized free loop.
The same complete history inside (W) retains every oscillator/Gibbs
factor. Each tag can be pulled out of its own labeled calendar integral,
but not across the sum over the first slab's terminal spin or labels. -/
theorem r102_original_rooted_tagged_calendar {n : ℕ} {Γ β s : ℝ}
    (hΓ : 0≤Γ) (hs : 0≤s) (hsβ : s≤β) (A B : Cube n→ℝ≥0∞)
    (W : History n→ℝ≥0∞) (mW : Measurable W) :
    ∫⁻ H,(A (spinPath H 0)*B (spinPath H s))*W H ∂freeLoops n Γ β =
      ENNReal.ofReal ((partition (basis (0 : Cube n→ℝ) Γ) β)⁻¹) *
      ∑' x : Cube n,∑' w : ℕ×ℕ,(ENNReal.ofReal (Γ^w.1)*ENNReal.ofReal (Γ^w.2)) *
        ∑ l : Fin w.1→Fin n,∑ r : Fin w.2→Fin n,
          (A x*B (r102FirstTagTerminal x l)) *
          ∫⁻ d,(if (∀j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)) then
            W (r102TwoSlabJoinedRecord s x l r d) else 0)
            ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β s := by
  let F (H : History n) := (A (spinPath H 0)*B (spinPath H s))*W H
  have mP (t : ℝ) : Measurable (fun H : History n=>spinPath H t) :=
    (measurable_pi_apply t).comp spin_meas
  have mF : Measurable F := ((measurable_of_finite A).comp (mP 0)).mul
    ((measurable_of_finite B).comp (mP s)) |>.mul mW
  change (∫⁻ H,F H ∂freeLoops n Γ β)=_
  rw [r102_original_freeLoops_twoSlab_lintegral Γ β s hΓ hs hsβ F mF]
  congr 1
  apply tsum_congr
  intro x
  apply tsum_congr
  intro w
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  let R := r102TwoSlabJoinedRecord s x l r
  let T := A x * B (r102FirstTagTerminal x l)
  have e := r102_twoSlab_joined_record_meas hs hsβ x l r
  by_cases h : ∀j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)
  · simp only [if_pos h]
    change (∫⁻ d,F (R d) ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β s)=
      T*(∫⁻ d,W (R d) ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β s)
    have mR : Measurable (fun d=>W (R d)) := mW.comp e
    calc
      _ = ∫⁻ d,T*W (R d) ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β s := by
        apply lintegral_congr_ae
        filter_upwards [r102_tag_cell_calendar_ae (p:=w.1) (q:=w.2) β s] with d hd
        obtain ⟨h0,h1⟩ := r102_original_labeled_root_and_cut_pins hs hsβ x l r d hd.1 hd.2
        change spinPath (R d) 0=x at h0
        change spinPath (R d) s=finish x w.1 (r102LabeledTape w.1 l d.1) at h1
        rw [r102_first_tag_terminal_exact] at h1
        change (A (spinPath (R d) 0)*B (spinPath (R d) s))*W (R d) = T*W (R d)
        rw [h0,h1]
      _ = _ := lintegral_const_mul T mR
  · simp only [if_neg h,lintegral_zero,mul_zero]

end SK.PhysicalRenewal.Mehl

end

-- SKR102OriginalTwoTaggedSlabTransport.lean SHA256 d111c92c5c3708be29c7b615b5d1eb1efc9038626e1059df92786c02e4f8a9fa
noncomputable section
open Micro Set MeasureTheory Filter Finset
open SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace ENNReal Classical
namespace SK.Slab18

variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype J] {N : ℕ}

/-- As in Pass18 `both_calendars`, with the literal chronological
exterior maps. No new semigroup or differential equation is solved. -/
theorem tagged_both_calendars (b b' : HilbertBasis I ℝ E) (d e : I → ℝ)
    (B P Q : E →L[ℝ] E) {A : ℝ} (ha : 0≤A)
    (lo : ∀ i,-A≤d i) (ll : ∀ i,-A≤e i)
    (k l : ℕ) (s : ℝ) {t : ℝ} (ht : 0≤t) (x : E) (L : E→L[ℝ] ℝ) :
    let D := spectralOrbit b d lo
    let F := spectralOrbit b' e ll
    twoSlabCalendarIntegral k l s t (fun r z =>
      L (gapWord F B (Q (gapWord D B (P x) k r)) l z)) =
    L (dysonWord F B (Q (dysonWord D B (P x) k s)) l t) := by
  intro D F
  unfold twoSlabCalendarIntegral
  simp_rw [one_calendar F B (spectralOrbit_continuous b' e ha ll) (orbit_local b' e ll)]
  exact one_calendar D B (spectralOrbit_continuous b d ha lo) (orbit_local b d lo)
    k s (P x) (L.comp ((order_map b' e B ha ll l ht).comp Q))

omit [CompleteSpace E] in
/-- The two actual ordered site lists are retained; the intermediate map
is applied after the last heat gap of the first slab. -/
theorem tagged_collapse_labels (D F : ℕ→E→L[ℝ] E) (X : Fin N→E→L[ℝ] E)
    (Γ : ℝ) (Q : E→L[ℝ] E) (x : E) (k l : ℕ) :
    r102IndexedHeatWord F (fun _ => Γ • ∑ i,X i) l
      (Q (r102IndexedHeatWord D (fun _ => Γ • ∑ i,X i) k x)) =
    Γ^(k+l) • ∑ w : (Fin k→Fin N)×(Fin l→Fin N),
      r102IndexedHeatWord F (r102TraceLabelInsertions X w.2) l
        (Q (r102IndexedHeatWord D (r102TraceLabelInsertions X w.1) k x)) := by
  rw [labels_sum D,map_smul,map_smul,map_sum,map_sum,Fintype.sum_prod_type]
  simp_rw [labels_sum F]
  simp only [pow_add,mul_smul,Finset.smul_sum]

def taggedEntries {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (P Q : E→L[ℝ] E)
    (Γ β : ℝ) (p : ℕ×ℕ) (i : I)
    (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ) : ℝ :=
  Γ^(p.1+p.2) * ∑ w : (Fin p.1→Fin N)×(Fin p.2→Fin N),
    ⟪a i,r102IndexedHeatWord
      (fun j=>r102SpinBathSlabHeat hΩ b₁ H₁ (r102TraceClockExtend e j))
      (r102TraceLabelInsertions X w.2) p.2
      (Q (r102IndexedHeatWord
        (fun j=>r102SpinBathSlabHeat hΩ b₀ H₀ (r102TraceClockExtend d j))
        (r102TraceLabelInsertions X w.1) p.1 (P (a i))))⟫_ℝ /
      r102FreeBathPartition Ω β

omit [CompleteSpace E] in
theorem tagged_cube_coefficient {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (P Q : E→L[ℝ] E)
    (Γ β : ℝ) (p : ℕ×ℕ) (i : I)
    (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ) :
    let B := Γ • ∑ j,X j
    taggedEntries hΩ a b₀ b₁ H₀ H₁ X P Q Γ β p i d e =
    ⟪a i,gapWord (r102SpinBathSlabHeat hΩ b₁ H₁) B
      (Q (gapWord (r102SpinBathSlabHeat hΩ b₀ H₀) B (P (a i)) p.1 d)) p.2 e⟫_ℝ /
      r102FreeBathPartition Ω β := by
  intro B
  unfold B taggedEntries
  rw [gap_to_indexed,gap_to_indexed,tagged_collapse_labels,real_inner_smul_right,inner_sum,
    ←Finset.sum_div,mul_div_assoc]

omit [CompleteSpace E] in
theorem tagged_entries_cont {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} (hC : 0≤C) {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (P Q : E→L[ℝ] E)
    (Γ β : ℝ) (p : ℕ×ℕ) (i : I) :
    Continuous (Function.uncurry (taggedEntries hΩ a b₀ b₁ H₀ H₁ X P Q Γ β p i)) := by
  unfold Function.uncurry taggedEntries
  apply continuous_const.mul
  apply continuous_finsetSum
  intro w _
  apply Continuous.div_const
  apply continuous_const.inner
  have h₀ := r102_walsh_bath_energy_floor hΩ H₀
  have h₁ := r102_walsh_bath_energy_floor hΩ H₁
  let Y := (Fin (p.1+1)→ℝ)×(Fin (p.2+1)→ℝ)
  have f := heat_word_cont (Y:=Y) (r102SpinBathSlabHeat hΩ b₀ H₀)
    (spectralOrbit_continuous b₀ _ hC h₀) (orbit_local b₀ _ h₀)
    (fun y=>r102TraceClockExtend y.1) (clock_cont _ continuous_fst)
    (r102TraceLabelInsertions X w.1) p.1 (continuous_const (y:=P (a i)))
  exact heat_word_cont (Y:=Y) (r102SpinBathSlabHeat hΩ b₁ H₁)
    (spectralOrbit_continuous b₁ _ hC h₁) (orbit_local b₁ _ h₁)
    (fun y=>r102TraceClockExtend y.2) (clock_cont _ continuous_snd)
    (r102TraceLabelInsertions X w.2) p.2 (Q.continuous.comp f)

theorem tagged_coefficient_calendar {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} (hC : 0≤C) {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (P Q : E→L[ℝ] E)
    (Γ β : ℝ) (p : ℕ×ℕ) (i : I) (s : ℝ) {t : ℝ} (ht : 0≤t) :
    let B := Γ • ∑ j,X j
    let L := (r102FreeBathPartition Ω β)⁻¹ • innerSL ℝ (a i)
    twoSlabCalendarIntegral p.1 p.2 s t (taggedEntries hΩ a b₀ b₁ H₀ H₁ X P Q Γ β p i) =
    L (dysonWord (r102SpinBathSlabHeat hΩ b₁ H₁) B
      (Q (dysonWord (r102SpinBathSlabHeat hΩ b₀ H₀) B (P (a i)) p.1 s)) p.2 t) := by
  intro B L
  refine Eq.trans ?_ (tagged_both_calendars b₀ b₁ _ _ B P Q hC
    (r102_walsh_bath_energy_floor hΩ H₀) (r102_walsh_bath_energy_floor hΩ H₁) p.1 p.2 s ht (a i) L)
  apply congrArg (twoSlabCalendarIntegral p.1 p.2 s t)
  funext d e
  rw [tagged_cube_coefficient,div_eq_inv_mul]
  rfl

/-- Exact operator-side trace, given only the explicit finite-calendar
absolute envelope for the tagged functions. All spectral/Volterra data
are the already-checked Pass18 choices. -/
theorem tagged_trace_join_of_envelope [Countable I] {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C M : ℝ} (hC : 0≤C) (hM : 0≤M)
    {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (P Q : E→L[ℝ] E) (Γ : ℝ) {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (U V : E→L[ℝ] E)
    (hu : ∀x,HasSum (fun k=>dysonWord (r102SpinBathSlabHeat hΩ b₀ H₀) (Γ • ∑ i,X i) x k s) (U x))
    (hv : ∀x,HasSum (fun k=>dysonWord (r102SpinBathSlabHeat hΩ b₁ H₁) (Γ • ∑ i,X i) x k t) (V x))
    (hAbs : ∀ p d e,(∀i,0<d i)→(∑ i,d i)=s→(∀i,0<e i)→(∑ i,e i)=t→
      (∑' i,ENNReal.ofReal |taggedEntries hΩ a b₀ b₁ H₀ H₁ X P Q Γ (s+t) p i d e|)≤
        ENNReal.ofReal (M*((p.1:ℝ)+(p.2:ℝ)+2)^Fintype.card J*((N:ℝ)*|Γ|)^(p.1+p.2))) :
    let W := taggedEntries hΩ a b₀ b₁ H₀ H₁ X P Q Γ (s+t)
    let z := fun p : ℕ×ℕ=>twoSlabCalendarIntegral p.1 p.2 s t (fun d e=>∑' i,W p i d e)
    Summable z ∧
    (∑' i,⟪a i,V (Q (U (P (a i))))⟫_ℝ) = r102FreeBathPartition Ω (s+t)*∑' p,z p := by
  intro W z
  let v (p : ℕ×ℕ) (i : I) := twoSlabCalendarIntegral p.1 p.2 s t (W p i)
  obtain ⟨hab,hcoeff,hexchange⟩ := r102_two_slab_factorial_trace_exchange hs ht hM
    (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg Γ)) (Fintype.card J) W
    (tagged_entries_cont hΩ a b₀ b₁ hC H₀ H₁ X P Q Γ (s+t)) hAbs
  have su : Summable (fun pi : (ℕ×ℕ)×I=>v pi.1 pi.2) := hab.of_abs
  refine ⟨su.prod.congr hcoeff,?_⟩
  let Z := r102FreeBathPartition Ω (s+t)
  have hp : 0<Z := r102_free_bath_partition_pos hΩ (add_pos hs ht)
  have h (i : I) : (∑' p,v p i) = Z⁻¹ * ⟪a i,V (Q (U (P (a i))))⟫_ℝ := by
    have sv : Summable (fun p=>v p i) := su.comp_injective (i:=fun p=>(p,i))
      (fun _ _ e=>congrArg Prod.fst e)
    exact r102_tagged_two_dyson_row_sum _ _ _ U V P Q s t (a i) (Z⁻¹ • innerSL ℝ (a i)) _ sv
      (fun k l=>tagged_coefficient_calendar hΩ a b₀ b₁ hC H₀ H₁ X P Q Γ (s+t) (k,l) i s ht.le)
      (hu _) hv
  have hx : (∑' i,∑' p,v p i) = ∑' p,z p := hexchange
  rw [←hx]
  simp_rw [h]
  rw [tsum_mul_left,mul_inv_cancel_left₀ hp.ne']

end SK.Slab18


end

-- SKR102OriginalTaggedOccupation.lean SHA256 352574f2c8969df9c1bd2a2cbc8298ccd1388c5b4bd7fc92f5fd7f59376ef7e9
noncomputable section
open Micro Set MeasureTheory Filter Finset
open SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical
namespace SK.Slab18

variable {J : Type} [Fintype J] {N p q : ℕ} {Ω : J→ℝ}

def taggedNormalizedWord (hΩ : ∀j,0<Ω j) (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ)
    {C : ℝ} (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (P Q : R102SpinBath N J→L[ℝ] R102SpinBath N J) (i : Cube N×(J→ℕ)) : ℝ :=
  let X := r102LabeledSpinFlip (n:=N) (J:=J)
  let a := r102CommonSpinOccupationBasis (n:=N) (J:=J)
  let D := r102SpinBathSlabHeat hΩ (r102OriginalUnperturbedSlabBasis Ω g site) h₀
  let F := r102SpinBathSlabHeat hΩ (r102OriginalUnperturbedSlabBasis Ω g' site) h₁
  ⟪a i,r102IndexedHeatWord (fun k=>F (e k)) (r102TraceLabelInsertions X r) q
    (Q (r102IndexedHeatWord (fun k=>D (d k)) (r102TraceLabelInsertions X l) p (P (a i))))⟫_ℝ /
    r102FreeBathPartition Ω β

/-- A tag reads the true first terminal spin of each ordered label word,
not the second word's endpoint and not a new spin draw. The scalar is
independent of the oscillator occupation and the two clock lists. -/
theorem tagged_normalized_word_factor (hn : 0<N) (hΩ : ∀j,0<Ω j)
    (S : FiniteBathFock J≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hS : ∀ z,S (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ)
    {C : ℝ} (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (A B : Cube N→ℝ) {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁)
    (i : Cube N×(J→ℕ)) :
    taggedNormalizedWord hΩ g g' site E h₀ h₁ β d e l r
      (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) i =
    (A i.1*B (r102FirstTagTerminal i.1 l)) * normalizedWord hΩ g g' site E h₀ h₁ β d e l r i := by
  let u : FiniteBathFock J := lp.single 2 i.2 1
  have eBasis : r102CommonSpinOccupationBasis i=r102CubeBathSection i.1 u := by
    rw [r102_common_spin_occupation_basis_at,r102_cube_bath_section_delta]
    have hD : (fun a b : J → ℕ => Classical.propDecidable (a=b)) =
        (inferInstance : DecidableEq (J→ℕ)) := Subsingleton.elim _ _
    rw [hD]
  have hmid := follow_word hΩ S hS g site E i.1 u d (labels hn l) p
  dsimp only at hmid
  rw [labels_on hn l] at hmid
  have hh := r102_labeled_finish_eq_fixed_word i.1 (labels hn l) (0 : Fin p→ℝ)
  rw [labels_on hn l,r102_first_tag_terminal_exact] at hh
  simp only [taggedNormalizedWord,normalizedWord,bound_change,eBasis]
  rw [r102_original_two_tag_sector_factor A B hC₀ hC₁ hA hB _ _ _ _ u _ hmid,
    real_inner_smul_right,←hh,mul_div_assoc]

/-- Fixed per-label joint occupation majorant, exactly the Pass18 bound
multiplied by the two actual finite spin-tag caps. -/
theorem tagged_normalized_word_abs (hn : 0<N) (hΩ : ∀j,0<Ω j)
    (S : FiniteBathFock J≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hS : ∀ z,S (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ) {C : ℝ} (hC : 0≤C)
    (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (h : orderedClockSum (fun i=>(d i:ℝ)) p+orderedClockSum (fun i=>(e i:ℝ)) q=β)
    (A B : Cube N→ℝ) {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁) :
    (∑' i,ENNReal.ofReal |taggedNormalizedWord hΩ g g' site E h₀ h₁ β d e l r
      (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) i|) ≤
    ENNReal.ofReal ((C₀*C₁)*r102ManyBodyTraceConstant (Cube N) β C*
      ((p:ℝ)+(q:ℝ)+2)^Fintype.card J) := by
  let X := r102LabeledSpinFlip (n:=N) (J:=J)
  have hu := r102_two_slab_many_body_normalized_abs hΩ r102CommonSpinOccupationBasis
    (r102OriginalUnperturbedSlabBasis Ω g site) (r102OriginalUnperturbedSlabBasis Ω g' site)
    hC h₀ h₁ (r102TraceLabelInsertions X l) (r102TraceLabelInsertions X r)
    (r102_trace_label_norm X r102_labeled_spin_flip_norm_le l)
    (r102_trace_label_norm X r102_labeled_spin_flip_norm_le r)
    (fun i=>(d i:ℝ)) (fun i=>(e i:ℝ)) (fun i=>(d i).property)
    (fun i=>(e i).property) p q
  dsimp only at hu
  rw [h] at hu
  let M := r102ManyBodyTraceConstant (Cube N) β C*((p:ℝ)+(q:ℝ)+2)^Fintype.card J
  have hU : (∑' i,ENNReal.ofReal |normalizedWord hΩ g g' site E h₀ h₁ β d e l r i|)≤ENNReal.ofReal M := hu
  have hc : 0≤C₀*C₁ := mul_nonneg hC₀ hC₁
  calc
    _ ≤ ∑' i,ENNReal.ofReal (C₀*C₁)*ENNReal.ofReal |normalizedWord hΩ g g' site E h₀ h₁ β d e l r i| := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [tagged_normalized_word_factor hn hΩ S hS g g' site E h₀ h₁ β d e l r A B hC₀ hC₁ hA hB,
        ←ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (r102_original_spin_tag_coeff_abs A B hC₀ hA hB i.1 _ _)
    _ ≤ ENNReal.ofReal (C₀*C₁)*ENNReal.ofReal M := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl hU
    _ = _ := by rw [←ENNReal.ofReal_mul hc]; dsimp [M]; congr 1; ring

/-- Countably many occupation numbers, then exact closure of the original
spin loop. No positive-term assumption on individual occupation entries. -/
theorem tagged_closed_sum (hn : 0<N) (hΩ : ∀j,0<Ω j)
    (S : FiniteBathFock J≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hS : ∀ z,S (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ)
    {C : ℝ} (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (x : Cube N) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (A B : Cube N→ℝ) {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁) :
    (∑' z,taggedNormalizedWord hΩ g g' site E h₀ h₁ β d e l r
      (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) (x,z)) =
    (A x*B (r102FirstTagTerminal x l)) *
      ((if ∀j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j) then
        singleWord hn hΩ S g g' site E d e x l r else 0)/r102FreeBathPartition Ω β) := by
  simp_rw [tagged_normalized_word_factor hn hΩ S hS g g' site E h₀ h₁ β d e l r A B hC₀ hC₁ hA hB]
  rw [tsum_mul_left,closed_sum hn hΩ S hS g g' site E h₀ h₁ β d e x l r]

theorem tagged_word_summable (hn : 0<N) (hΩ : ∀j,0<Ω j)
    (S : FiniteBathFock J≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hS : ∀ z,S (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ) {C : ℝ} (hC : 0≤C)
    (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (l : Fin p→Fin N) (r : Fin q→Fin N)
    (h : orderedClockSum (fun i=>(d i:ℝ)) p+orderedClockSum (fun i=>(e i:ℝ)) q=β)
    (A B : Cube N→ℝ) {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁) :
    Summable (taggedNormalizedWord hΩ g g' site E h₀ h₁ β d e l r
      (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB)) := by
  have H := tagged_normalized_word_abs hn hΩ S hS g g' site E hC h₀ h₁ β d e l r h A B hC₀ hC₁ hA hB
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
  have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top ht)
  apply Summable.of_norm
  simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,Real.norm_eq_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] using hs

def taggedClosedValue (hn : 0<N) (hΩ : ∀j,0<Ω j)
    (S : FiniteBathFock J≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (A B : Cube N→ℝ) (p q : ℕ) :=
  ∑ l : Fin p→Fin N,∑ r : Fin q→Fin N,∑ x : Cube N,
    (A x*B (r102FirstTagTerminal x l)) *
      (if ∀j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j) then
        singleWord hn hΩ S g g' site E d e x l r else 0)

theorem tagged_sum_labels (hn : 0<N) (hΩ : ∀j,0<Ω j)
    (S : FiniteBathFock J≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hS : ∀ z,S (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J→ℝ) (site : J→Fin N) (E : Cube N→ℝ) {C : ℝ} (hC : 0≤C)
    (h₀ : ∀x,-C≤r102OriginalSlabOffset Ω g E x)
    (h₁ : ∀x,-C≤r102OriginalSlabOffset Ω g' E x) (β : ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (A B : Cube N→ℝ) (p q : ℕ)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁)
    (h : orderedClockSum (fun i=>(d i:ℝ)) p+orderedClockSum (fun i=>(e i:ℝ)) q=β) :
    (∑' i,∑ w : (Fin p→Fin N)×(Fin q→Fin N),
      taggedNormalizedWord hΩ g g' site E h₀ h₁ β d e w.1 w.2
        (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) i) =
    taggedClosedValue hn hΩ S g g' site E d e A B p q / r102FreeBathPartition Ω β := by
  let W := (Fin p→Fin N)×(Fin q→Fin N)
  let F (w : W) := taggedNormalizedWord hΩ g g' site E h₀ h₁ β d e w.1 w.2
    (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB)
  have hs (w : W) : Summable (F w) :=
    tagged_word_summable hn hΩ S hS g g' site E hC h₀ h₁ β d e w.1 w.2 h A B hC₀ hC₁ hA hB
  rw [Summable.tsum_finsetSum (f:=F) (fun i _=>hs i),Fintype.sum_prod_type]
  unfold taggedClosedValue
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun r _=>?_
  rw [(hs (l,r)).tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [tagged_closed_sum hn hΩ S hS g g' site E h₀ h₁ β d e x l r A B hC₀ hC₁ hA hB,mul_div_assoc]

end SK.Slab18


end

-- SKR102OriginalTaggedPhysicalCells.lean SHA256 398b6f954013890ff1c5878527a0ae69a56acabbd5438ea79c7cb3250f8f0115
noncomputable section
open Micro Set MeasureTheory Filter Finset
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical
namespace SK.Slab18
variable {n m p q : ℕ} {β s : ℝ}

def physicalTaggedEntries (Γ β : ℝ) (G : Sample n) (a w : Fin (m+1)→ℝ)
    (hw : ∀j,0<w j) (c r : ℝ)
    (P Q : Space n m→L[ℝ] Space n m) :=
  taggedEntries (rate_pos (n:=n) hw) r102CommonSpinOccupationBasis
    (slabFrame β a w c n) (slabFrame β a w r n)
    (r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw)
      (drive n β a w c) (drive n β a w r) (energy G) (energy G)).2.1
    (r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw)
      (drive n β a w c) (drive n β a w r) (energy G) (energy G)).2.2
    r102LabeledSpinFlip P Q Γ β

/-- The original same-sample two-slab occupation entries, now retaining
the two literal spin tags, have the old factorial envelope times their
two exact finite uniform caps. No cut- or volume-dependent cap is used. -/
theorem physical_tagged_point_envelope (hn : 0<n) (Γ β : ℝ) (G : Sample n)
    (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (A B : Cube n→ℝ)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁)
    (d : Fin (p+1)→ℝ) (e : Fin (q+1)→ℝ)
    (hd : ∀i,0<d i) (he : ∀i,0<e i) (ht : (∑ i,d i)+(∑ i,e i)=β) :
    let M := (C₀*C₁)*r102ManyBodyTraceConstant (Cube n) β
      (max (r102OriginalSlabBound (rates n w) (drive n β a w c) (energy G))
        (r102OriginalSlabBound (rates n w) (drive n β a w r) (energy G)))
    (∑' i,ENNReal.ofReal |physicalTaggedEntries Γ β G a w hw c r
      (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) (p,q) i d e|)≤
    ENNReal.ofReal (M*((p:ℝ)+(q:ℝ)+2)^Fintype.card (Mode n m)*((n:ℝ)*|Γ|)^(p+q)) := by
  intro M
  have W := r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw)
    (drive n β a w c) (drive n β a w r) (energy G) (energy G)
  let D (i : ℕ) : {t : ℝ // 0<t} := ⟨r102TraceClockExtend d i,r102_trace_clock_extend_positive hd i⟩
  let F (i : ℕ) : {t : ℝ // 0<t} := ⟨r102TraceClockExtend e i,r102_trace_clock_extend_positive he i⟩
  let P := r102OriginalSpinTag (J:=Mode n m) A C₀ hC₀ hA
  let Q := r102OriginalSpinTag (J:=Mode n m) B C₁ hC₁ hB
  let V (v : (Fin p→Fin n)×(Fin q→Fin n)) :=
    taggedNormalizedWord (rate_pos hw) (drive n β a w c) (drive n β a w r) Prod.fst
      (energy G) W.2.1 W.2.2 β D F v.1 v.2 P Q
  have hClock : orderedClockSum (fun i=>(D i:ℝ)) p+orderedClockSum (fun i=>(F i:ℝ)) q=β := by
    change orderedClockSum (r102TraceClockExtend d) p+orderedClockSum (r102TraceClockExtend e) q=β
    rw [r102_trace_clock_extend_sum,r102_trace_clock_extend_sum]
    exact ht
  change (∑' i,ENNReal.ofReal |Γ^(p+q)*∑ v,V v i|)≤_
  apply r102_finite_cube_trace_label_envelope n p q Γ V (by
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₀ hC₁)
      (r102_many_body_trace_constant_nonneg (Cube n) _ _)) (by positivity))
  intro v
  exact tagged_normalized_word_abs hn (rate_pos hw) S hS (drive n β a w c) (drive n β a w r)
    Prod.fst (energy G) W.1 W.2.1 W.2.2 β D F v.1 v.2 hClock A B hC₀ hC₁ hA hB

theorem physical_tagged_absolute_entry (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (A B : Cube n→ℝ)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁)
    {u : Fin p→ℝ} {v : Fin q→ℝ}
    (hu : u∈strictAbsoluteCalendar p s) (hv : v∈strictAbsoluteCalendar q (β-s)) :
    r102FreeBathPartition (rates n w) β *
      (∑' i,physicalTaggedEntries Γ β G a w hw c r
        (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) (p,q) i
        (absoluteCalendarGaps p s u) (absoluteCalendarGaps q (β-s) v)) =
    Γ^(p+q) * taggedClosedValue hn (rate_pos hw) S (drive n β a w c) (drive n β a w r)
      Prod.fst (energy G) (r102PositiveSlabGaps hs hu) (r102PositiveSlabGaps (sub_pos.mpr ht) hv) A B p q := by
  have hp := rate_pos (n:=n) hw
  have H := r102_original_two_slab_offset_bounds hp (drive n β a w c) (drive n β a w r)
    (energy G) (energy G)
  have hclock :
      orderedClockSum (fun i=>(r102PositiveSlabGaps hs hu i:ℝ)) p +
          orderedClockSum (fun i=>(r102PositiveSlabGaps (sub_pos.mpr ht) hv i:ℝ)) q=β := by
    rw [r102_positive_slab_clock_total,r102_positive_slab_clock_total,add_sub_cancel]
  have E := tagged_sum_labels hn hp S hS (drive n β a w c) (drive n β a w r) Prod.fst
    (energy G) H.1 H.2.1 H.2.2 β (r102PositiveSlabGaps hs hu)
    (r102PositiveSlabGaps (sub_pos.mpr ht) hv) A B p q hC₀ hC₁ hA hB hclock
  simp only [physicalTaggedEntries,taggedEntries,gap_clock hs hu,gap_clock (sub_pos.mpr ht) hv,
    tsum_mul_left]
  erw [E,mul_left_comm,mul_div_cancel₀ _ (r102_free_bath_partition_pos hp (hs.trans ht)).ne']

end SK.Slab18

end

-- SKR102OriginalTaggedPhysicalIntegrals.lean SHA256 7e11a0bb503fda79ec57eb27c76c0eac04f22f95c804f1ba6837175afbd32361
noncomputable section
open Micro Set MeasureTheory Filter Finset
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical
namespace SK.Slab18
variable {n m p q : ℕ} {β s : ℝ}

def taggedOnCalendar (hn : 0<n) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (A B : Cube n→ℝ) (p q : ℕ) (z : (Fin p→ℝ)×(Fin q→ℝ)) :=
  ∑ l : Fin p→Fin n,∑ k : Fin q→Fin n,∑ x : Cube n,
    (A x*B (r102FirstTagTerminal x l)) *
      closedRead hn hs ht (rate_pos hw) S (drive n β a w c) (drive n β a w r)
        Prod.fst (energy G) x l k z

def taggedScalarCell (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (A B : Cube n→ℝ) (p : ℕ×ℕ) :=
  ∫ z,Γ^(p.1+p.2)*taggedOnCalendar hn hs ht G a w hw S c r A B p.1 p.2 z
    ∂r102TwoSlabAbsoluteMeasure p.1 p.2 β s

theorem physical_tagged_scalar_cell (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (A B : Cube n→ℝ)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁) (p q : ℕ) :
    let W := physicalTaggedEntries Γ β G a w hw c r
        (r102OriginalSpinTag A C₀ hC₀ hA) (r102OriginalSpinTag B C₁ hC₁ hB) (p,q)
    Integrable (fun z=>Γ^(p+q)*taggedOnCalendar hn hs ht G a w hw S c r A B p q z)
      (r102TwoSlabAbsoluteMeasure p q β s) ∧
    r102FreeBathPartition (rates n w) β *
      twoSlabCalendarIntegral p q s (β-s) (fun d e=>∑' i,W i d e) =
    taggedScalarCell hn Γ hs ht G a w hw S c r A B (p,q) := by
  intro W
  let Z := r102FreeBathPartition (rates n w) β
  let V := fun z=>∑' i,readGaps β s (W i) z
  let μ := r102TwoSlabAbsoluteMeasure p q β s
  have H := r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw)
    (drive n β a w c) (drive n β a w r) (energy G) (energy G)
  let M := (C₀*C₁)*r102ManyBodyTraceConstant (Cube n) β
      (max (r102OriginalSlabBound (rates n w) (drive n β a w c) (energy G))
        (r102OriginalSlabBound (rates n w) (drive n β a w r) (energy G)))*
    ((p:ℝ)+(q:ℝ)+2)^Fintype.card (Mode n m)*((n:ℝ)*|Γ|)^(p+q)
  have hM : 0≤M := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hC₁)
      (r102_many_body_trace_constant_nonneg (Cube n) _ _)) (by positivity)) (by positivity)
  have E := integrated_trace hs ht hM W
    (tagged_entries_cont _ _ _ _ H.1 H.2.1 H.2.2 _ _ _ Γ β (p,q))
    (fun d e hd hs' he ht'=>physical_tagged_point_envelope hn Γ β G a w hw S hS c r A B
      hC₀ hC₁ hA hB d e hd he (by rw [hs',ht',add_sub_cancel]))
  have eq : (fun z=>Z*V z) =ᵐ[μ]
      (fun z=>Γ^(p+q)*taggedOnCalendar hn hs ht G a w hw S c r A B p q z) := by
    filter_upwards [inside p q β s] with z hz
    have K := physical_tagged_absolute_entry hn Γ hs ht G a w hw S hS c r A B hC₀ hC₁ hA hB hz.1 hz.2
    exact K.trans (by
      congr 1
      simp [taggedClosedValue,taggedOnCalendar,closedRead,bathRead,hz.1,hz.2,mul_ite])
  refine ⟨(E.1.const_mul Z).congr eq,?_⟩
  have e : twoSlabCalendarIntegral p q s (β-s) (fun d e=>∑' i,W i d e)=∫ z,V z ∂μ := E.2
  rw [e,←integral_const_mul]
  exact integral_congr_ae eq

def taggedMassRead (hn : 0<n) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (A B : Cube n→ℝ) (x : Cube n) (p : ℕ×ℕ) :=
  ∑ l : Fin p.1→Fin n,∑ k : Fin p.2→Fin n,
    ENNReal.ofReal (A x*B (r102FirstTagTerminal x l)) *
    ∫⁻ z,(if ∀j,Even (r102LabelHits l j) ↔ Even (r102LabelHits k j) then
      ENNReal.ofReal (bathRead hn hs ht (rate_pos hw) S (drive n β a w c)
        (drive n β a w r) Prod.fst (energy G) x l k z) else 0)
      ∂r102TwoSlabAbsoluteMeasure p.1 p.2 β s

/-- The same Γ powers and actual loop closure, now with both positive
spin tags kept inside the labeled spin sum and outside the clocks. -/
theorem physical_tagged_mass_cell (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (A B : Cube n→ℝ) (hAp : ∀x,0≤A x) (hBp : ∀x,0≤B x)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁) (p : ℕ×ℕ) :
    0≤taggedScalarCell hn Γ hs ht G a w hw S c r A B p ∧
    ENNReal.ofReal (taggedScalarCell hn Γ hs ht G a w hw S c r A B p) =
      ∑ x,(ENNReal.ofReal (Γ^p.1)*ENNReal.ofReal (Γ^p.2)) *
        taggedMassRead hn hs ht G a w hw S c r A B x p := by
  let T (x : Cube n) (l : Fin p.1→Fin n) (r' : Fin p.2→Fin n) z :=
    closedRead hn hs ht (rate_pos hw) S (drive n β a w c) (drive n β a w r)
      Prod.fst (energy G) x l r' z
  have R (z : (Fin p.1→ℝ)×(Fin p.2→ℝ)) :
      taggedOnCalendar hn hs ht G a w hw S c r A B p.1 p.2 z =
        ∑ x,∑ l : Fin p.1→Fin n,∑ r' : Fin p.2→Fin n,
          (A x*B (r102FirstTagTerminal x l))*T x l r' z := by
    calc
      _ = ∑ l : Fin p.1→Fin n,∑ x : Cube n,∑ r' : Fin p.2→Fin n,
          (A x*B (r102FirstTagTerminal x l))*T x l r' z := by
        unfold taggedOnCalendar
        apply Finset.sum_congr rfl
        intro l _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have H := positive_integral (r102TwoSlabAbsoluteMeasure p.1 p.2 β s)
    (pow_nonneg hΓ (p.1+p.2)) (taggedOnCalendar hn hs ht G a w hw S c r A B p.1 p.2)
    (fun x l r' z=>(A x*B (r102FirstTagTerminal x l))*T x l r' z) R
    (fun x l r' z=>mul_nonneg (mul_nonneg (hAp x) (hBp _))
      (closed_nonneg hn hs ht (rate_pos hw) S (drive n β a w c) (drive n β a w r)
        Prod.fst (energy G) x l r' z))
    (fun x l r'=>aemeasurable_const.mul
      (closed_measurable hn hs ht (rate_pos hw) S hS (drive n β a w c) (drive n β a w r)
        Prod.fst (energy G) x l r'))
    (physical_tagged_scalar_cell hn Γ hs ht G a w hw S hS c r A B hC₀ hC₁ hA hB p.1 p.2).1
  refine ⟨H.1,H.2.trans ?_⟩
  simp_rw [ENNReal.ofReal_mul (mul_nonneg (hAp _) (hBp _)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    pow_add,ENNReal.ofReal_mul (pow_nonneg hΓ _),T,closedRead,apply_ite ENNReal.ofReal,
    ENNReal.ofReal_zero,taggedMassRead]

end SK.Slab18

end

-- SKR102OriginalRootedTaggedNormalization.lean SHA256 946f2183cc447d47c9db3f6deb5284abd8e1f03f4ce41ed5340a097a01f91315
noncomputable section
open Micro Set MeasureTheory Filter Finset WardSpectral
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical BigOperators
namespace SK.Slab18
variable {n m : ℕ} {β s : ℝ}

def taggedMassTrace (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (A B : Cube n→ℝ) : ℝ≥0∞ :=
  ∑' x : Cube n,∑' p : ℕ×ℕ,(ENNReal.ofReal (Γ^p.1)*ENNReal.ofReal (Γ^p.2))*
    taggedMassRead hn hs ht G a w hw S c r A B x p

theorem tagged_mass_total_of_summable (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (A B : Cube n→ℝ) (hAp : ∀x,0≤A x) (hBp : ∀x,0≤B x)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁)
    (su : Summable (taggedScalarCell hn Γ hs ht G a w hw S c r A B)) :
    taggedMassTrace hn Γ hs ht G a w hw S c r A B ≠ ⊤ ∧
    (∑' p,taggedScalarCell hn Γ hs ht G a w hw S c r A B p) =
      (taggedMassTrace hn Γ hs ht G a w hw S c r A B).toReal := by
  have step := physical_tagged_mass_cell hn hΓ hs ht G a w hw S hS c r A B hAp hBp hC₀ hC₁ hA hB
  have eq : ENNReal.ofReal (∑' p,taggedScalarCell hn Γ hs ht G a w hw S c r A B p) =
      taggedMassTrace hn Γ hs ht G a w hw S c r A B := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p=>(step p).1) su,taggedMassTrace,
      ENNReal.tsum_comm (α:=Cube n)]
    exact tsum_congr fun p=>(step p).2.trans (tsum_fintype _).symm
  rw [←eq,ENNReal.toReal_ofReal (tsum_nonneg fun p=>(step p).1)]
  exact ⟨ENNReal.ofReal_ne_top,rfl⟩


end SK.Slab18

end

-- SKR102OriginalRootedTaggedTraceJoin.lean SHA256 7d954a96fc4c8ce0fbc8a119d605b6aba8cb84f1dbddef01251dd22909ac7af7
noncomputable section
open Micro Set MeasureTheory Filter Finset WardSpectral
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical BigOperators
namespace SK.Slab18
variable {n m : ℕ} {β s : ℝ}

/-- A controlled client of the exact original same-amplitude Hamiltonian.
Both full heat operators T are supplied by Pass18 `full_heat` for this
same G,mode list, β and Γ. No arbitrarily translated interval is used. -/
theorem physical_rooted_tagged_trace_mass (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (S : FiniteBathFock (Mode n m)≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hS : ∀z,S (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (A B : Cube n→ℝ) (hAp : ∀x,0≤A x) (hBp : ∀x,0≤B x)
    {C₀ C₁ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hA : ∀x,|A x|≤C₀) (hB : ∀x,|B x|≤C₁)
    (T : ℝ→Space n m→L[ℝ] Space n m)
    (hHeat : ∀ x u,0≤u → HasSum (fun k=>dysonWord
      (r102OriginalUnperturbedSlabHeat (rate_pos hw) (drive n β a w 1) Prod.fst (energy G))
      (insert n m Γ) x k u) (T u x)) :
    let P := r102OriginalSpinTag A C₀ hC₀ hA
    let Q := r102OriginalSpinTag B C₁ hC₁ hB
    let R : Frame17 n m := r102CommonSpinOccupationBasis
    (∑' i,⟪R i,T (β-s) (Q (T s (P (R i))))⟫_ℝ) =
      (taggedMassTrace hn Γ hs ht G a w hw S 1 1 A B).toReal := by
  intro P Q R
  let Ω := rates n w
  let g := drive n β a w 1
  let C := max (r102OriginalSlabBound Ω g (energy G)) (r102OriginalSlabBound Ω g (energy G))
  let M := (C₀*C₁)*r102ManyBodyTraceConstant (Cube n) β C
  have hp : ∀i,0<Ω i := rate_pos hw
  have H := r102_original_two_slab_offset_bounds hp g g (energy G) (energy G)
  have hM : 0≤M := mul_nonneg (mul_nonneg hC₀ hC₁) (r102_many_body_trace_constant_nonneg (Cube n) _ _)
  have sb : s+(β-s)=β := by ring
  have hu : ∀ x,HasSum (fun k=>dysonWord
      (r102SpinBathSlabHeat hp (slabFrame β a w 1 n) H.2.1) (Γ • ∑ j,r102LabeledSpinFlip j) x k s)
      (T s x) := by
    intro x
    rw [slabFrame,bound_change]
    exact hHeat x s hs.le
  have hv : ∀ x,HasSum (fun k=>dysonWord
      (r102SpinBathSlabHeat hp (slabFrame β a w 1 n) H.2.2) (Γ • ∑ j,r102LabeledSpinFlip j) x k (β-s))
      (T (β-s) x) := by
    intro x
    rw [slabFrame,bound_change]
    exact hHeat x (β-s) (sub_nonneg.mpr ht.le)
  have E := tagged_trace_join_of_envelope hp R (slabFrame β a w 1 n) (slabFrame β a w 1 n)
    H.1 hM H.2.1 H.2.2 r102LabeledSpinFlip P Q Γ hs (sub_pos.mpr ht) (T s) (T (β-s)) hu hv
    (by
      intro p d e hd hds he het
      rw [sb]
      exact physical_tagged_point_envelope hn Γ β G a w hw S hS 1 1 A B hC₀ hC₁ hA hB
        d e hd he (by rw [hds,het,sb]))
  dsimp only at E
  rw [sb] at E
  let z (p : ℕ×ℕ) := twoSlabCalendarIntegral p.1 p.2 s (β-s)
    (fun d e=>∑' i,physicalTaggedEntries Γ β G a w hw 1 1 P Q p i d e)
  let Z := r102FreeBathPartition Ω β
  have hE : Summable z ∧
      (∑' i,⟪R i,T (β-s) (Q (T s (P (R i))))⟫_ℝ)=Z*(∑' p,z p) := E
  have hcell (p : ℕ×ℕ) : Z*z p=taggedScalarCell hn Γ hs ht G a w hw S 1 1 A B p :=
    (physical_tagged_scalar_cell hn Γ hs ht G a w hw S hS 1 1 A B hC₀ hC₁ hA hB p.1 p.2).2
  have hsu : Summable (taggedScalarCell hn Γ hs ht G a w hw S 1 1 A B) :=
    (hE.1.mul_left Z).congr hcell
  rw [hE.2,←tsum_mul_left]
  simp_rw [hcell]
  exact (tagged_mass_total_of_summable hn hΓ hs ht G a w hw S hS 1 1 A B hAp hBp hC₀ hC₁ hA hB hsu).2


end SK.Slab18

end
