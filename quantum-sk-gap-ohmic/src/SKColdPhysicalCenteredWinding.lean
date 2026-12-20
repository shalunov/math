module
public import SKColdPhysicalUniformWinding

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Classical
namespace SKCold.Winding

private theorem winding_start_arith {r M : ℕ} (hr : 0<r) (hM : 2≤M)
    (z : ℤ) (hz : |(z:ℝ)|≤(r:ℝ)/2) :
    ∃ b c : ℕ, 0<c ∧
      ((r:ℝ)*((M:ℝ)-3/2)<b) ∧ ((r:ℝ)*((M:ℝ)-3/2)<c) ∧
      ∀ k : ℕ,
        ((b+r*k+(r-1):ℕ):ℤ)=z+(r:ℤ)*((M+k:ℕ):ℤ) ∧
        -((c+r*k+(r-1):ℕ):ℤ)=z-(r:ℤ)*((M+k:ℕ):ℤ) := by
  let b₁ : ℤ := z+(r:ℤ)*(M:ℤ)-((r:ℤ)-1)
  let c₁ : ℤ := -z+(r:ℤ)*(M:ℤ)-((r:ℤ)-1)
  have hzb := (abs_le.mp hz).1
  have hzc := (abs_le.mp hz).2
  have hbR : (r:ℝ)*((M:ℝ)-3/2)<(b₁:ℝ) := by
    dsimp [b₁]
    push_cast
    linarith
  have hcR : (r:ℝ)*((M:ℝ)-3/2)<(c₁:ℝ) := by
    dsimp [c₁]
    push_cast
    linarith
  have hbase : 0≤(r:ℝ)*((M:ℝ)-3/2) := by
    have hm : (2:ℝ)≤(M:ℝ) := by exact_mod_cast hM
    exact mul_nonneg (by positivity) (by linarith)
  have hb : 0≤b₁ := by exact_mod_cast (hbase.trans_lt hbR).le
  have hc : 0<c₁ := by exact_mod_cast hbase.trans_lt hcR
  have hb₁ : (b₁.toNat:ℤ)=b₁ := Int.toNat_of_nonneg hb
  have hc₁ : (c₁.toNat:ℤ)=c₁ := Int.toNat_of_nonneg hc.le
  have hb₂ : (b₁.toNat:ℝ)=(b₁:ℝ) := by exact_mod_cast hb₁
  have hc₂ : (c₁.toNat:ℝ)=(c₁:ℝ) := by exact_mod_cast hc₁
  have hcN : 0<c₁.toNat := by
    have ht : (0:ℤ)<(c₁.toNat:ℤ) := by rwa [hc₁]
    exact_mod_cast ht
  refine ⟨b₁.toNat,c₁.toNat,hcN,(by rwa [hb₂]),(by rwa [hc₂]),?_⟩
  intro k
  push_cast [Nat.cast_sub (show 1≤r from hr)]
  rw [hb₁,hc₁]
  constructor <;> dsimp [b₁,c₁] <;> ring

/-- Exact M→∞ control in the centered representative, uniformly over every
sufficiently fine physical mesh of the fixed circle β. The disjoint β blocks
begin above (M-3/2)β as in the source. -/
theorem physicalCenteredWinding_uniform {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ → ℝ} (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ ε : ℝ≥0∞, 0<ε →
      ∃ M : ℕ, ∀ (h : ℝ) (r : ℕ) (z : ℤ), 0<h → h≤h₀ →
        0<r → β=h*r → |(z:ℝ)|≤(r:ℝ)/2 →
        (∑' k : ℕ, physicalRenewal Γ K h (z+(r:ℤ)*((M+k:ℕ):ℤ)) / ENNReal.ofReal h) +
        (∑' k : ℕ, physicalRenewal Γ K h (z-(r:ℤ)*((M+k:ℕ):ℤ)) / ENNReal.ofReal h) ≤ ε := by
  obtain ⟨h₀,h₀p,hW⟩ := physicalUniform_wind hΓ hβ hI he hn hm hs
  refine ⟨h₀,h₀p,?_⟩
  intro ε hε
  obtain ⟨R,hRp,hR⟩ := hW ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (R/β+3/2)
  have hM2 : 2≤M := by
    by_contra hn₂
    have hh₂ : (M:ℝ)≤1 := by exact_mod_cast (show M≤1 by omega)
    linarith [div_nonneg hRp hβ.le]
  have hMr : R<β*((M:ℝ)-3/2) := by
    rw [mul_comm]
    apply (div_lt_iff₀ hβ).mp
    linarith
  refine ⟨M,?_⟩
  intro h r z hh hh₀ hr hsc hz
  obtain ⟨b,c,hc,hbR,hcR,hEq⟩ := winding_start_arith hr hM2 z hz
  have hphys : R<h*((r:ℝ)*((M:ℝ)-3/2)) := by
    rwa [←mul_assoc,←hsc]
  have hApp := hR h r b c hh hh₀ hr hc hsc
    (hphys.trans (mul_lt_mul_of_pos_left hbR hh))
    (hphys.trans (mul_lt_mul_of_pos_left hcR hh))
  have hpos (k : ℕ) := (hEq k).1
  have hneg (k : ℕ) := (hEq k).2
  simpa only [hpos,hneg] using hApp

end SKCold.Winding
end
#print axioms SKCold.Winding.physicalCenteredWinding_uniform
