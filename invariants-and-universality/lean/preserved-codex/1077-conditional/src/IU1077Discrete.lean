import IU1077Cocycle

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Set Filter

variable {G D K : Type} [Group G] [Group D] [Group K]

/-- The Bernoulli shift has no nonconstant countable factor, including
left-right twisted actions. A positive mass fibre has a finite orbit,
so its stabilizer is infinite and acts ergodically. -/
theorem countable_factor [Infinite D] [Countable K]
    (i : D →* G) (hi : Injective i) (a b : D →* K)
    (f : (G → Bool) → K) (mf : ∀ k, MeasurableSet {x | f x = k})
    (hf : ∀ d, ∀ᵐ x ∂fair G, f (shift (i d) x) = a d * f x * (b d)⁻¹) :
    ∃ k, ∀ᵐ x ∂fair G, f x = k := by
  let A (k : K) := {x | f x = k}
  have pos : ∃ k, fair G (A k) ≠ 0 := by
    by_contra! he
    have h := measure_iUnion_null he
    have heq : (⋃ k, A k) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,rfl⟩
    rw [heq,measure_univ] at h
    exact one_ne_zero h
  obtain ⟨k,hk⟩ := pos
  let p (d : D) := a d * k * (b d)⁻¹
  have equiv (d : D) : ∀ᵐ x ∂fair G, x ∈ A k ↔ shift (i d) x ∈ A (p d) := by
    filter_upwards [hf d] with x hx
    change f x = k ↔ f (shift (i d) x) = a d * k * (b d)⁻¹
    rw [hx,mul_left_inj,mul_right_inj]
  have hs (d : D) : fair G (A (p d)) = fair G (A k) := by
    rw [← (shift_preserving (i d)).measure_preimage (mf (p d)).nullMeasurableSet]
    apply measure_congr
    filter_upwards [equiv d] with x hx using propext hx.symm
  have : Finite (range p) := by
    by_contra! hin
    let B (q : range p) := A q.val
    have hd : Pairwise (onFun Disjoint B) := by
      intro u v huv
      exact disjoint_left.mpr fun _ h h' =>
        huv (Subtype.ext (Eq.trans (Eq.symm h) h'))
    have he (q : range p) : fair G (B q) = fair G (A k) := by
      obtain ⟨q,d,rfl⟩ := q
      exact hs d
    apply measure_ne_top (fair G) (⋃ q, B q)
    rw [measure_iUnion hd (fun q => mf q.val)]
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hk
  let P (d : D) : range p := ⟨p d,d,rfl⟩
  obtain ⟨q,hq⟩ := Finite.exists_infinite_fiber P
  obtain ⟨s,hs'⟩ := q.property
  let H : Subgroup D := {
    carrier := {d | a d * k = k * b d}
    one_mem' := by simp
    mul_mem' := by
      intro u v hu hv
      change a u * k = k * b u at hu
      change a v * k = k * b v at hv
      change a (u*v) * k = k * b (u*v)
      rw [map_mul,map_mul,mul_assoc,hv,← mul_assoc,hu,mul_assoc]
    inv_mem' := by
      intro u hu
      change a u * k = k * b u at hu
      change a u⁻¹ * k = k * b u⁻¹
      rw [map_inv,map_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,hu,mul_inv_cancel_right] }
  have mem (y : P ⁻¹' {q}) : s⁻¹ * y.val ∈ H := by
    have he : p y.val = p s := (congrArg Subtype.val (show P y.val = q from y.property)).trans hs'.symm
    change a y.val * k * (b y.val)⁻¹ = a s * k * (b s)⁻¹ at he
    change a (s⁻¹ * y.val) * k = k * b (s⁻¹ * y.val)
    rw [map_mul,map_mul,map_inv,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul,
      ← mul_assoc,← mul_assoc]
    exact mul_inv_eq_iff_eq_mul.mp he
  have : Infinite (H.map i) := Infinite.of_injective
    (fun y : P ⁻¹' {q} => (⟨i (s⁻¹ * y.val),_,mem y,rfl⟩ : H.map i))
    (fun _ _ h => Subtype.ext (mul_left_cancel (hi (congrArg Subtype.val h))))
  refine ⟨k,ae_iff.mpr ?_⟩
  apply (ergodic_shift (H.map i) (A k) (mf k) ?_).resolve_left hk
  intro g hg
  obtain ⟨d,hd,rfl⟩ := hg
  have hp : p d = k := mul_inv_eq_iff_eq_mul.mpr hd
  simpa only [hp] using equiv d

end
end IU1077
