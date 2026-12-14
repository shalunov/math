module
public import Steiner.Similarity
public import Steiner.Examples
public import Steiner.DensityObstruction

@[expose] public section

noncomputable section
namespace Steiner.Raw
open Filter Topology Density

def testsApart (v : I → V) (hd : orientedVolume v ≠ 0) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → separated v hd i j

def impossible (v : I → V) : Prop :=
  ∀ S : Inclusive v, ∃ b ∈ S.val, (b.radius:ℂ) ∉ solvableByRad ℚ ℂ

variable {v : I → V} (hd : orientedVolume v ≠ 0)

lemma apart_iff : testsApart v hd ↔ (normalized v hd).disjointTests :=
  ⟨fun h {_ _} e => (separated_iff hd _ _).mp (h e),
    fun h {_ _} e => (separated_iff hd _ _).mpr (h e)⟩

lemma transfer (hr : ∃ q : ℚ, (q:ℝ) = radius v)
    (h : ∀ S : (normalized v hd).Inclusive,
      ∃ b ∈ S.val, (b.radius : ℂ) ∉ solvableByRad ℚ ℂ) :
    impossible v := by
  intro S
  obtain ⟨F,rfl⟩ := (inclusiveEquiv v hd).surjective S
  obtain ⟨b,hb,hn⟩ := h F
  refine ⟨rescale v b, Finset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
  intro he
  apply hn
  change ((radius v * b.radius:ℝ):ℂ) ∈ solvableByRad ℚ ℂ at he
  rw [Complex.ofReal_mul] at he
  have hq : ((radius v:ℝ):ℂ) ∈ solvableByRad ℚ ℂ := by
    obtain ⟨q,e⟩ := hr
    rw [← e]
    simp
  have e := div_mem he hq
  rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (radius_pos hd).ne')] at e

theorem attainable (k : ℕ) (hk : k ≤ 2) :
    ∃ (v : I → V) (h : orientedVolume v ≠ 0), touchesCount v h = k ∧
      Nat.card (Strict v) = 4-2*k ∧ Nat.card (Inclusive v) = 4-k := by
  obtain ⟨T,hT,_⟩ := Steiner.attainable k hk
  let v := T.atScale 0 1
  have h : orientedVolume v ≠ 0 := T.atScale_volume 0 zero_lt_one
  have eh : touchesCount v h = k := by
    rw [count_eq h,T.atScale_normed 0 zero_lt_one,hT]
  obtain ⟨_,_,_,hs,hi,_⟩ := count h
  rw [eh] at hs hi
  exact ⟨v,h,eh,hs,hi⟩

set_option maxHeartbeats 1000000 in
/-- A positive rational scale and rational translation preserve the
obstruction and can recover the original scale and position as closely as desired. -/
lemma rational_scale (U : Frame) {r ε : ℝ} (hr : 0 < r) (c : V)
    (h : ∀ i, ‖U.atScale c r i - v i‖ < ε) :
    ∃ (a : Fin 3 → ℚ) (b : ℚ), 0 < (b:ℝ) ∧
      ∀ i, ‖U.atScale (WithLp.toLp 2 (fun j => (a j:ℝ))) b i - v i‖ < ε := by
  let X := (Fin 3 → ℝ) × ℝ
  let f : (Fin 3 → ℚ) → (Fin 3 → ℝ) := fun a j => a j
  have hd₁ : DenseRange f := DenseRange.piMap (X:=fun _ : Fin 3 => ℚ)
    (Y:=fun _ : Fin 3 => ℝ) (f:=fun _ a => (a:ℝ)) (fun _ => Rat.denseRange_cast)
  have hd₂ := hd₁.prodMap (Rat.denseRange_cast (𝕜:=ℝ))
  let u : X := (c.ofLp,r)
  have hpos : ∀ᶠ x : X in 𝓝 u, 0 < x.2 :=
    continuous_snd.continuousAt.tendsto.eventually (lt_mem_nhds hr)
  have hc : ∀ᶠ x : X in 𝓝 u, ∀ i, ‖U.atScale (WithLp.toLp 2 x.1) x.2 i - v i‖ < ε := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun x : X => ‖U.atScale (WithLp.toLp 2 x.1) x.2 i - v i‖) := by
      exact (((PiLp.continuous_toLp _ _).comp continuous_fst).add
        (continuous_snd.smul continuous_const) |>.sub continuous_const).norm
    have hi : ‖U.atScale (WithLp.toLp 2 u.1) u.2 i - v i‖ < ε := h i
    exact (hcont.continuousAt (x:=u)).tendsto.eventually (gt_mem_nhds hi)
  obtain ⟨⟨a,b⟩,ha⟩ := hd₂.mem_nhds (hpos.and hc)
  exact ⟨a,b,ha⟩

/-- Density in the full twelve vertex coordinates, not just up to similarity. -/
theorem dense (h : testsApart v hd) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : I → V) (hw : orientedVolume w ≠ 0),
      (∀ i, ‖w i-v i‖ < ε) ∧ (∀ i j, ∃ a : ℚ, (a:ℝ) = w i j) ∧ testsApart w hw ∧
      Nat.card (Strict w) = 4 ∧ Nat.card (Inclusive w) = 4 ∧ impossible w := by
  let T := normalized v hd
  have hr := radius_pos hd
  obtain ⟨U,hu,hq,ha,_,_,hn⟩ := Density.dense T ((apart_iff hd).mp h) (div_pos hε hr)
  have he (i : I) : ‖U.atScale (center v) (radius v) i - v i‖ < ε := by
    have hw : v i = center v + radius v • T.v i := by
      change v i = center v + radius v • ((radius v)⁻¹ • (v i-center v))
      rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
    rw [hw,Frame.atScale,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (lt_div_iff₀' hr).mp (hu i)
  obtain ⟨a,b,hb,hh⟩ := rational_scale U hr _ he
  let c : V := WithLp.toLp 2 (fun j => (a j:ℝ))
  let w := U.atScale c b
  have hw : orientedVolume w ≠ 0 := U.atScale_volume c hb
  have hw' : normalized w hw = U := U.atScale_normed c hb
  have hs : testsApart w hw := (apart_iff hw).mpr (by rw [hw']; exact ha)
  have hz : touchesCount w hw = 0 := by rw [count_eq hw,hw']; exact (U.disjoint_counts ha).1
  obtain ⟨_,_,_,st,inc,_⟩ := count hw
  rw [hz] at st inc
  refine ⟨w,hw,hh,?_,hs,st,inc,transfer hw ⟨b,(U.atScale_radius c hb).symm⟩ ?_⟩
  · intro i j
    obtain ⟨q,hq'⟩ := hq i j
    refine ⟨a j + b*q,?_⟩
    change _ = (a j:ℝ) + b * U.v i j
    push_cast
    rw [hq']
  rw [hw']
  exact hn

end Steiner.Raw

namespace Steiner.Disphenoid
open Raw

def integers : I → V :=
  ![vec 4 3 1, vec 4 (-3) (-1),vec (-4) 3 (-1),vec (-4) (-3) 1]

lemma coordinates : T.atScale 0 (12/13) = integers := by
  funext i
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [Frame.atScale,T,verts,integers,vec]

theorem integer_example :
    Nat.card (Raw.Strict integers) = 4 ∧ Nat.card (Raw.Inclusive integers) = 4 ∧
      Raw.impossible integers := by
  rw [← coordinates]
  have hr : 0 < (12:ℝ)/13 := by norm_num
  have hd := T.atScale_volume 0 hr
  have he := T.atScale_normed 0 hr
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.card_congr (strictEquiv _ hd),he]
    exact counts.2.1
  · rw [← Nat.card_congr (inclusiveEquiv _ hd),he]
    exact counts.2.2
  apply transfer hd ⟨12/13,by rw [T.atScale_radius 0 hr]; norm_num⟩
  rw [he]
  exact no_radical_solution

end Steiner.Disphenoid
