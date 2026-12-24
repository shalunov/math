import PrintedDualDirectedProjection1184
import PrintedBoundaryPredualSequence1184

noncomputable section
open Set Filter
open scoped Topology InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- The restriction to the positive cone of the genuine principal-band
projection on the Riesz–Kantorovich continuous dual. -/
def rkBoundaryProjection (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (v : StrongDual ℝ Z) (hv : 0≤v) : StrongDual ℝ Z :=
  Classical.choose (rk_principal_positive_projection_exists τ v hτ hv)

theorem rkBoundaryProjection_spec (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (v : StrongDual ℝ Z) (hv : 0≤v) :
    let p := rkBoundaryProjection τ hτ v hv
    0≤p ∧ p≤v ∧ p∈rkPrincipalBand τ ∧ τ⊓(v-p)=0 ∧
      ∀ x≥0,p x=sSup (range fun n : ℕ=>(v⊓n • τ) x) :=
  Classical.choose_spec (rk_principal_positive_projection_exists τ v hτ hv)

theorem rkBoundaryProjection_max (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (v : StrongDual ℝ Z) (hv : 0≤v)
    {p : StrongDual ℝ Z} (hp : 0≤p) (hpv : p≤v) (hb : p∈rkPrincipalBand τ) :
    p≤rkBoundaryProjection τ hτ v hv := by
  let b := rkBoundaryProjection τ hτ v hv
  obtain ⟨_,hbv,_,hqb,_⟩ := rkBoundaryProjection_spec τ hτ v hv
  let q := v-b
  have hq : 0≤q := sub_nonneg.mpr hbv
  have hh := hb q hq hqb
  rw [abs_of_nonneg hp] at hh
  have hj : p+q=p⊔q := by simpa only [hh,zero_add] using (inf_add_sup p q).symm
  have H : p+q≤v := hj.trans_le (sup_le hpv (sub_le_self _ (rkBoundaryProjection_spec τ hτ v hv).1))
  have H' : p≤v-q := le_sub_iff_add_le.mpr H
  change p≤v-(v-b) at H'
  simpa only [sub_sub_cancel] using H'

theorem rkBoundaryProjection_unique (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (v : StrongDual ℝ Z) (hv : 0≤v)
    {p : StrongDual ℝ Z} (hp : 0≤p) (hpv : p≤v) (hb : p∈rkPrincipalBand τ)
    (hq : τ⊓(v-p)=0) : p=rkBoundaryProjection τ hτ v hv := by
  refine le_antisymm (rkBoundaryProjection_max τ hτ v hv hp hpv hb) ?_
  obtain ⟨h0,hB,hband,_,_⟩ := rkBoundaryProjection_spec τ hτ v hv
  let b := rkBoundaryProjection τ hτ v hv
  let q := v-p
  have hbq := hband q (sub_nonneg.mpr hpv) hq
  rw [abs_of_nonneg h0] at hbq
  change b⊓q=0 at hbq
  have hj : b+q=b⊔q := by simpa only [hbq,zero_add] using (inf_add_sup b q).symm
  have H : b+q≤v := hj.trans_le (sup_le hB (sub_le_self _ hp))
  have H' : b≤v-q := le_sub_iff_add_le.mpr H
  change b≤v-(v-p) at H'
  simpa only [sub_sub_cancel] using H'

def rkBoundarySingular (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (u : StrongDual ℝ Z) : StrongDual ℝ Z :=
  |u|-rkBoundaryProjection τ hτ |u| (abs_nonneg u)

theorem rkBoundarySingular_nonneg (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (u : StrongDual ℝ Z) : 0≤rkBoundarySingular τ hτ u :=
  sub_nonneg.mpr (rkBoundaryProjection_spec τ hτ |u| (abs_nonneg u)).2.1

theorem rkBoundarySingular_le (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (u : StrongDual ℝ Z) : rkBoundarySingular τ hτ u≤|u| :=
  sub_le_self _ (rkBoundaryProjection_spec τ hτ |u| (abs_nonneg u)).1

theorem rkBoundarySingular_eq_zero_iff (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (u : StrongDual ℝ Z) : rkBoundarySingular τ hτ u=0 ↔ u∈rkPrincipalBand τ := by
  have h := rkBoundaryProjection_spec τ hτ |u| (abs_nonneg u)
  constructor
  · intro hz
    have he : |u| = rkBoundaryProjection τ hτ |u| (abs_nonneg u) := sub_eq_zero.mp hz
    intro f hf ht
    rw [he]
    simpa only [abs_of_nonneg h.1] using h.2.2.1 f hf ht
  · intro hb
    have hb' : |u|∈rkPrincipalBand τ := by simpa only [rkPrincipalBand,mem_ofPred_eq,abs_abs] using hb
    exact sub_eq_zero.mpr (rkBoundaryProjection_max τ hτ |u| (abs_nonneg u)
      (abs_nonneg _) le_rfl hb' |>.antisymm h.2.1)

def rkBoundaryTerm (τ u : StrongDual ℝ Z) (n : ℕ) : StrongDual ℝ Z :=
  |u|-(|u|⊓n • τ)

theorem rkBoundaryTerm_posPart (τ u : StrongDual ℝ Z) (n : ℕ) :
    rkBoundaryTerm τ u n=(|u|-n • τ)⁺ := by
  change |u|-(|u|⊓n • τ) = (|u|-n • τ)⊔0
  simp only [sub_eq_add_neg,neg_inf,add_sup,add_neg_cancel, sup_comm]

theorem rkBoundaryTerm_nonneg (τ u : StrongDual ℝ Z) (n : ℕ) :
    0≤rkBoundaryTerm τ u n := sub_nonneg.mpr inf_le_left

theorem rkBoundaryTerm_le (τ u : StrongDual ℝ Z) (n : ℕ) (x : Z) (_hx : 0≤x)
    (z : Z) (hz : |z|≤x) :
    u z-(n:ℝ)*τ |z|≤rkBoundaryTerm τ u n x := by
  have hm := rkDual_positive_monotone (rkBoundaryTerm_nonneg τ u n) hz
  have hu := (le_abs_self _).trans (rkDual_abs_eval_all u z)
  have hτ := rkDual_le_iff.mp (inf_le_right : |u|⊓n • τ≤n • τ) (abs_nonneg z)
  have hτ' : (n • τ) |z| = (n:ℝ)*τ |z| := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n τ]
    rfl
  rw [hτ'] at hτ
  change |u| |z|-(|u|⊓n • τ) |z|≤rkBoundaryTerm τ u n x at hm
  linarith only [hm,hu,hτ]

theorem rkBoundaryTerm_sup_formula [PosSMulMono ℝ Z] (τ u : StrongDual ℝ Z)
    (hτ : 0≤τ) (n : ℕ) (x : Z) (hx : 0≤x) :
    rkBoundaryTerm τ u n x =
      sSup ((fun z=>u z-(n:ℝ)*τ |z|) '' {z : Z | |z|≤x}) := by
  let B := (fun z=>u z-(n:ℝ)*τ |z|) '' {z : Z | |z|≤x}
  have hneB : B.Nonempty := ⟨_,⟨0,by change |(0:Z)|≤x; simpa only [abs_zero] using hx,rfl⟩⟩
  have hB : BddAbove B := ⟨rkBoundaryTerm τ u n x,by
    rintro _ ⟨z,hz,rfl⟩
    exact rkBoundaryTerm_le τ u n x hx z hz⟩
  refine le_antisymm ?_ (csSup_le hneB (by rintro _ ⟨z,hz,rfl⟩; exact rkBoundaryTerm_le τ u n x hx z hz))
  rw [rkBoundaryTerm_posPart, rkDual_positivePart_eq, rkPositivePart_apply _ hx]
  refine csSup_le ⟨_,⟨0,⟨le_rfl,hx⟩,rfl⟩⟩ ?_
  rintro _ ⟨y,⟨hy,hyx⟩,rfl⟩
  change |u| y-(n • τ) y ≤ sSup B
  have hτ' : (n • τ) y = (n:ℝ)*τ y := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n τ]
    rfl
  rw [hτ']
  apply sub_le_iff_le_add.mpr
  rw [printed_dual_riesz_kantorovich_abs u hy]
  refine csSup_le ⟨_,⟨0,by change |(0:Z)|≤y; simpa only [abs_zero] using hy,rfl⟩⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  change |z|≤y at hz
  have h := le_csSup hB (show u z-(n:ℝ)*τ |z|∈B from ⟨z,hz.trans hyx,rfl⟩)
  have hn := mul_le_mul_of_nonneg_left (rkDual_positive_monotone hτ hz) (Nat.cast_nonneg n)
  linarith only [h,hn]

theorem rkBoundaryTrunc_bdd (u τ : StrongDual ℝ Z) (x : Z) (hx : 0≤x) :
    BddAbove (range fun n : ℕ=>(|u|⊓n • τ) x) :=
  ⟨|u| x,by rintro _ ⟨n,rfl⟩; exact rkDual_le_iff.mp inf_le_left hx⟩

theorem rkBoundarySingular_le_term (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (u : StrongDual ℝ Z) (x : Z) (hx : 0≤x) (n : ℕ) :
    rkBoundarySingular τ hτ u x≤rkBoundaryTerm τ u n x := by
  have h := (rkBoundaryProjection_spec τ hτ |u| (abs_nonneg u)).2.2.2.2 x hx
  change |u| x-rkBoundaryProjection τ hτ |u| (abs_nonneg u) x≤
    |u| x-(|u|⊓n • τ) x
  rw [h]
  exact sub_le_sub_left (le_csSup (rkBoundaryTrunc_bdd u τ x hx) (mem_range_self n)) _

theorem rkBoundaryTerm_exists_lt (τ : StrongDual ℝ Z) (hτ : 0≤τ)
    (u : StrongDual ℝ Z) (x : Z) (hx : 0≤x) {a : ℝ}
    (ha : rkBoundarySingular τ hτ u x<a) :
    ∃ m : ℕ,rkBoundaryTerm τ u m x<a := by
  have h := (rkBoundaryProjection_spec τ hτ |u| (abs_nonneg u)).2.2.2.2 x hx
  change |u| x-rkBoundaryProjection τ hτ |u| (abs_nonneg u) x<a at ha
  rw [h] at ha
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (range_nonempty _)
    (show |u| x-a<sSup (range fun n : ℕ=>(|u|⊓n • τ) x) by linarith only [ha])
  exact ⟨m,by change |u| x-(|u|⊓m • τ) x<a; linarith only [hm]⟩

omit [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] in
theorem rkBoundary_weakStar_normBound [CompleteSpace Z]
    (K : Set (StrongDual ℝ Z)) (hc : IsCompact (StrongDual.toWeakDual '' K)) :
    ∃ M : ℝ,0≤M ∧ ∀ u∈K,‖u‖≤M := by
  have h := WeakDual.isBounded_toWeakDual_preimage_iff_isBounded.mpr
    (WeakDual.isBounded_iff_isVonNBounded.mpr (hc.isVonNBounded ℝ))
  obtain ⟨M,hM⟩ := h.exists_norm_le
  exact ⟨max 0 M,le_max_left _ _,fun u hu=>(hM u (mem_image_of_mem _ hu)).trans (le_max_right _ _)⟩

theorem rkBoundary_singular_value_le [CompleteSpace Z] [PosSMulMono ℝ Z]
    (K D : Set (StrongDual ℝ Z)) (hKD : D⊆K)
    (hD : ∀ x : Z,∃ e∈D,∀ u∈K,u x≤e x)
    (M : ℝ) (hM : 0≤M) (hB : ∀ u∈K,‖u‖≤M)
    (τ : StrongDual ℝ Z) (hτ : 0≤τ) (x : Z) (hx : 0≤x)
    {a : ℝ} (ha : ∀ e∈D,rkBoundarySingular τ hτ e x≤a)
    {u : StrongDual ℝ Z} (hu : u∈K) : rkBoundarySingular τ hτ u x≤a := by
  by_contra! h
  obtain ⟨b,hab,hb⟩ := exists_between h
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  have choose (n : ℕ) : ∃ z : Z, |z|≤x ∧ c<u z-((n+1:ℕ):ℝ)*τ |z| := by
    have ht := hc.trans_le (rkBoundarySingular_le_term τ hτ u x hx (n+1))
    rw [rkBoundaryTerm_sup_formula τ u hτ (n+1) x hx] at ht
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := exists_lt_of_lt_csSup
      (show ((fun z=>u z-((n+1:ℕ):ℝ)*τ |z|) '' {z : Z | |z|≤x}).Nonempty from
        ⟨_,⟨0,by change |(0:Z)|≤x; simpa only [abs_zero] using hx,rfl⟩⟩) ht
    exact ⟨z,hz,hz'⟩
  let z (n : ℕ) := Classical.choose (choose n)
  have hzx (n : ℕ) : |z n|≤x := (Classical.choose_spec (choose n)).1
  have hz (n : ℕ) : ‖z n‖≤‖x‖ :=
    norm_le_norm_of_abs_le_abs ((hzx n).trans (le_abs_self _))
  have hpos (n : ℕ) : 0≤τ |z n| := hτ (abs_nonneg _)
  have hzc (n : ℕ) : c≤u (z n) := ((Classical.choose_spec (choose n)).2).le.trans
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hpos n)))
  have hτz (n : ℕ) : τ |z n|≤(‖u‖*‖x‖-c)/((n+1:ℕ):ℝ) := by
    have hp : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
    apply (le_div_iff₀ hp).mpr
    have U := (le_abs_self (u (z n))).trans ((Real.norm_eq_abs _ ▸ u.le_opNorm (z n)).trans
      (mul_le_mul_of_nonneg_left (hz n) (norm_nonneg u)))
    have H := (Classical.choose_spec (choose n)).2
    change c<u (z n)-((n+1:ℕ):ℝ)*τ |z n| at H
    linarith only [H,U,mul_comm (((n+1:ℕ):ℝ)) (τ |z n|)]
  have htop : Tendsto (fun n : ℕ => (‖u‖*‖x‖-c)/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n=>τ |z n|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hpos hτz
  apply rk_boundary_sequence K D hKD hD hu hM hB z hz hzc hbc
  intro e he
  obtain ⟨m,hm⟩ := rkBoundaryTerm_exists_lt τ hτ e x hx ((ha e he).trans_lt hab)
  have hl : Tendsto (fun n=>(m:ℝ)*τ |z n|) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (m:ℝ)
  have hne : ∀ᶠ n in atTop, (m:ℝ)*τ |z n|<b-rkBoundaryTerm τ e m x :=
    hl.eventually (gt_mem_nhds (sub_pos.mpr hm))
  filter_upwards [hne] with n hn
  have H := rkBoundaryTerm_le τ e m x hx (z n) (hzx n)
  linarith only [hn,H]

/-- The exact scalar equality at every original positive predual vector,
for the original weak-star topology and every original genuine boundary. -/
theorem printed_singular_mass_value_11_8_4 [CompleteSpace Z] [PosSMulMono ℝ Z]
    (K D : Set (StrongDual ℝ Z)) (_hK : K.Nonempty)
    (hc : IsCompact (StrongDual.toWeakDual '' K)) (_hconv : Convex ℝ K)
    (hKD : D⊆K) (hD : ∀ x : Z,∃ e∈D,∀ u∈K,u x≤e x)
    (τ : StrongDual ℝ Z) (hτ : 0≤τ) (x : Z) (hx : 0≤x) :
    sSup ((fun u=>rkBoundarySingular τ hτ u x) '' K)=
      sSup ((fun e=>rkBoundarySingular τ hτ e x) '' D) := by
  obtain ⟨M,hM,hB⟩ := rkBoundary_weakStar_normBound K hc
  let E (u : StrongDual ℝ Z) := rkBoundarySingular τ hτ u x
  have hneD : D.Nonempty := (hD 0).imp fun _ h=>h.1
  have hBK : BddAbove (E '' K) := by
    refine ⟨M*‖x‖,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (rkDual_le_iff.mp (rkBoundarySingular_le τ hτ u) hx).trans
      ((le_abs_self _).trans (((Real.norm_eq_abs _ ▸ (|u|).le_opNorm x).trans
        (by rw [rkDual_norm_abs]; exact mul_le_mul_of_nonneg_right (hB u hu) (norm_nonneg x)))))
  have hBD : BddAbove (E '' D) := hBK.mono (image_mono hKD)
  apply le_antisymm
  · refine csSup_le (_hK.image E) ?_
    rintro _ ⟨u,hu,rfl⟩
    exact rkBoundary_singular_value_le K D hKD hD M hM hB τ hτ x hx
      (fun e he=>le_csSup hBD (mem_image_of_mem E he)) hu
  · refine csSup_le (hneD.image E) ?_
    rintro _ ⟨e,he,rfl⟩
    exact le_csSup hBK (mem_image_of_mem E (hKD he))

#print axioms rkBoundaryProjection_unique
#print axioms printed_singular_mass_value_11_8_4
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end
