module
public import TransverseLimit14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.Transfer14
variable {p r B : ℕ} {T D : ℝ→Data p}
def quotTable (T : ℝ→Data p) (t s : ℝ) : Data p :=
  fun a z => (T s a z - T t a z)/(s-t)
theorem quotient_coherent {t s : ℝ} (hs : Coherent r (T s)) (ht : Coherent r (T t)) :
    Coherent r (quotTable T t s) := by
  intro a ha x y hx hy θ hθ
  have e := ((hs a ha x y hx hy θ hθ).sub (ht a ha x y hx hy θ hθ)).div_const (s-t)
  convert e using 1
  · funext u;rfl
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  dsimp [quotTable];ring

/-- True horizontal derivatives of all transverse jet entries inherit their
transverse recurrence. The constants are local in horizontal time, and no
joint second differentiability is assumed. -/
theorem horizontal_transfer {A C t : ℝ} (ht : t∈Ioo A C)
    (hv : ∀s∈Ioo A C,Coherent (r+2) (T s))
    (hx : ∀s∈Ioo A C, ∀a,(∀i,a i≤r+2) → ∀z,cube z →
      HasDerivAt (fun u=>T u a z) (D s a z) s)
    (bound : ∀s∈Ioo A C, TableBound (r+2) B (D s)) :
    StrongCoherent r (D t) ∧ TableBound r B (D t) := by
  have hlim : Converges (𝓝[≠] t) (r+2) (quotTable T t) (D t) := by
    intro a ha z hz
    apply (hx t ht a ha z hz).tendsto_slope.congr'
    filter_upwards with s;rw [slope_def_field];rfl
  refine ⟨limit_coherent hlim (B:=B) ?_,fun a ha =>bound t ht a (fun i=> (ha i).trans (by omega))⟩
  have hmem : ∀ᶠ s in 𝓝[≠] t, s∈Ioo A C := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hmem,self_mem_nhdsWithin] with s hs hst
  refine ⟨quotient_coherent (hv s hs) (hv t ht),?_⟩
  intro a ha z hz
  have hh := (convex_Ioo A C).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hx u hu a ha z hz).differentiableAt)
    (fun u hu=>by rw [(hx u hu a ha z hz).deriv,Real.norm_eq_abs];exact bound u hu a ha z hz) ht hs
  rw [quotTable,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst))]
  simpa only [Real.norm_eq_abs] using hh

/-- Agreement at EVERY legal rectangular mixed derivative word; particularly
this does not rely on fake terminal entries of the original weak jet table. -/
theorem horizontal_mixed {A C t : ℝ} (ht : t∈Ioo A C)
    (hv : ∀s∈Ioo A C,Coherent (r+2) (T s))
    (hx : ∀s∈Ioo A C, ∀a,(∀i,a i≤r+2) → ∀z,cube z →
      HasDerivAt (fun u=>T u a z) (D s a z) s)
    (bound : ∀s∈Ioo A C, TableBound (r+2) B (D s))
    (w : List (Fin p)) (hw : ∀ i, orderOf w i ≤ r) {z : Space p} (hz : cube z) :
    Uniform.SurfaceSigns.mixed ((D t) 0) w z = D t (orderOf w) z :=
  (horizontal_transfer ht hv hx bound).1.mixed_eq w hw hz
end EAC.ResultI.Count.HP.Geo.Transfer14
