module
public import LaurentModel
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

theorem annulus_event {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), P z) :
    ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, T < ‖w‖ → P w⁻¹ := by
  obtain ⟨r,hr,hinc⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [eventually_gt_atTop r⁻¹] with T hT
  intro w hw
  have hl := hT.trans hw
  have hp := (inv_pos.mpr hr).trans hl
  exact hinc ⟨mem_ball_zero_iff.mpr (by rw [norm_inv]; exact (inv_lt_comm₀ hp hr).mpr hl),
    inv_ne_zero (norm_pos_iff.mp hp)⟩

theorem leading_box {ι : Type} [Finite ι] {f : ι → ℂ → ℂ} {d : ℕ} {a : ι → ℂ}
    (h : ∀ i, Leading (f i) d (a i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, T < ‖w‖ → ‖w‖ < 2*T →
      ∀ i, ‖f i w⁻¹‖ ≤ C*T^d := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i => ‖a i‖ + 1)
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  have hb : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i, ‖z^d * f i z‖ < D := by
    rw [Filter.eventually_all]
    intro i
    exact (Tendsto.norm (h i)).eventually_lt_const
      ((lt_add_one _).trans_le ((hB (mem_range_self i)).trans (le_max_right _ _)))
  refine ⟨D*2^d,one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num)),?_⟩
  filter_upwards [annulus_event hb,eventually_gt_atTop 0] with T hT hp
  intro w hw hw' i
  have h1 := hT _ hw i
  rw [norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_eq_div] at h1
  have h2 := (div_lt_iff₀ (pow_pos (hp.trans hw) d)).mp h1
  rw [mul_assoc,← mul_pow]
  exact h2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le _)
    (zero_le_one.trans hD))

theorem meromorphic_box {ι : Type} [Finite ι] {f : ι → ℂ → ℂ}
    (h : ∀ i, MeromorphicAt (f i) 0) :
    ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, T < ‖w‖ → ‖w‖ < 2*T →
      ∀ i, ‖f i w⁻¹‖ ≤ C*T^m := by
  choose k a ha using fun i => meromorphic_lead (h i)
  obtain ⟨m,hm⟩ := Finite.bddAbove_range k
  have hlim : ∀ i, Leading (f i) m (if k i = m then a i else 0) := by
    intro i
    split_ifs with he
    · rw [← he]; exact (ha i).1
    · exact raise_lead (ha i).1 ((hm (mem_range_self i)).lt_of_ne he)
  exact ⟨m, leading_box (a := fun i => if k i = m then a i else 0) hlim⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T1Space X] [PreconnectedSpace X]
  {n k : ℕ} {A : Rows k n} {v : Vec k} {V : Set (Point n)}

def InBox {N : ℕ} (rows : Fin N → Row n) (M : ℕ) (R : ℝ) (x : Vec n) :=
  (∀ i, ‖lin (rows i) x‖ ≤ R) ∧ ‖x‖ ≤ R^M

/-- The two heights of TeX 448–471. All points counted are distinct
additive vectors satisfying the original equation in V. -/
theorem LaurentModel.boxes (L : LaurentModel X V A v) :
    ∃ (M : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧ ∀ H : ℝ, ∃ R : ℝ, H ≤ R ∧
      ∃ s : Finset (Vec n), δ*R ≤ s.card ∧
        ∀ x ∈ s, InBox L.row M R x ∧ graph x ∈ V ∧ addMap A x = v := by
  classical
  obtain ⟨a,d,b,hd,hb,c,hc,ht⟩ := L.roots
  obtain ⟨B,hB,h1⟩ := leading_box (f := fun i z => lin (L.row i) (L.x (L.u a z))) hb
  obtain ⟨m,C,hC,h2⟩ := meromorphic_box (f := fun i z => L.x (L.u a z) i) (L.mer a)
  let K := max B C
  have hbK : B ≤ K := le_max_left _ _
  have hcK : C ≤ K := le_max_right _ _
  have hK := hB.trans hbK
  have hp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨m+1,c/K,by omega,div_pos hc hp,?_⟩
  intro H
  obtain ⟨T,ht',ht1,ht2,hT,hTH⟩ := (ht.and (h1.and (h2.and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop H))))).exists
  obtain ⟨s,hs,hinj,hp'⟩ := ht'
  let R := K*T^d
  have hn : 0 ≤ T := zero_le_one.trans hT
  have hTR : T ≤ R := (le_self_pow₀ hT hd.ne').trans (le_mul_of_one_le_left (by positivity) hK)
  have hCR : C ≤ R := hcK.trans (le_mul_of_one_le_right hp.le (one_le_pow₀ hT))
  have hR : 0 ≤ R := hn.trans hTR
  refine ⟨R,hTH.trans hTR,s.image (L.point a),?_,?_⟩
  · rw [Finset.card_image_iff.mpr hinj,show c/K*R = c*T^d by
      dsimp [R]; rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']]
    exact hs
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hu,hm⟩ := hp' w hw
    refine ⟨⟨fun i => (ht1 w hl hu i).trans (mul_le_mul_of_nonneg_right hbK (pow_nonneg hn d)),
      (pi_norm_le_iff_of_nonneg (pow_nonneg hR _)).mpr ?_⟩,hm⟩
    intro i
    rw [pow_succ',show L.point a w i = L.x (L.u a w⁻¹) i from rfl]
    exact (ht2 w hl hu i).trans
      (mul_le_mul hCR (pow_le_pow_left₀ hn hTR _) (pow_nonneg hn _) hR)
end EAC.ResultI
end
