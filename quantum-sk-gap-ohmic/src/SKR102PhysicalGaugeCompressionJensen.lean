module

public import SKR102OriginalUnperturbedSlabChecked
public import SKWordLimit

@[expose] public section


noncomputable section
open scoped BigOperators InnerProductSpace lp Classical
namespace SK.PhysicalRenewal.Mehl

variable {I F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1100000

private theorem gauge_weight_summable {b : HilbertBasis I ℝ E} {e : I→ℝ}
    (u : (r102SpectralNumber b e).domain) (t : ℝ) :
    Summable (fun i=>(-t*e i)*(b.repr (u:E) i)^2) := by
  let d : lp (fun _ : I=>ℝ) 2 := ⟨fun i=>e i*b.repr (u:E) i,u.property⟩
  have h := (lp.summable_inner d (b.repr (u:E))).mul_left (-t)
  refine h.congr (fun i=>?_)
  change (-t)*inner ℝ (e i*b.repr (u:E) i) (b.repr (u:E) i) =
    (-t*e i)*(b.repr (u:E) i)^2
  rw [Real.inner_apply]
  ring

/-- Spectral form of Jensen at a unit domain vector. No finite truncation
of that vector or boundedness of the physical energy operator is required. -/
theorem r102_gauge_exp_compression_one (b : HilbertBasis I ℝ E) (e : I→ℝ)
    (t : ℝ) (hS : Summable (fun i=>Real.exp (-t*e i)))
    (u : (r102SpectralNumber b e).domain) (hu : ‖(u:E)‖=1) :
    Real.exp (-t*inner ℝ (u:E) (r102SpectralNumber b e u)) ≤
      ∑' i,Real.exp (-t*e i)*(b.repr (u:E) i)^2 := by
  let w i := (b.repr (u:E) i)^2
  let x i := -t*e i
  let m := -t*inner ℝ (u:E) (r102SpectralNumber b e u)
  have w0 (i : I) : 0≤w i := sq_nonneg _
  have hs : Summable w := by
    apply (lp.summable_inner (b.repr (u:E)) (b.repr (u:E))).congr
    intro i
    change ⟪b.repr (u:E) i,b.repr (u:E) i⟫_ℝ=(b.repr (u:E) i)^2
    rw [Real.inner_apply,pow_two]
  have w1 : (∑' i,w i)=1 := by
    have e := lp.inner_eq_tsum (𝕜:=ℝ) (b.repr (u:E)) (b.repr (u:E))
    rw [b.repr.inner_map_map,real_inner_self_eq_norm_sq,hu,one_pow] at e
    simpa only [w,Real.inner_apply,pow_two] using e.symm
  have wb (i : I) : w i≤1 := by
    rw [←w1]
    exact hs.le_tsum i (fun j _=>w0 j)
  have hx : Summable (fun i=>x i*w i) := gauge_weight_summable u t
  have x1 : (∑' i,x i*w i)=m := by
    have hh := lp.inner_eq_tsum (𝕜:=ℝ) (b.repr (u:E)) (b.repr (r102SpectralNumber b e u))
    rw [b.repr.inner_map_map] at hh
    unfold m
    rw [hh,←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [Real.inner_apply,r102_spectral_number_repr]
    dsimp [x,w]
    ring
  have hR : Summable (fun i=>Real.exp (x i)*w i) :=
    Summable.of_nonneg_of_le (fun i=>mul_nonneg (Real.exp_pos _).le (w0 i))
      (fun i=>mul_le_of_le_one_right (Real.exp_pos _).le (wb i)) hS
  let f (i : I) := Real.exp m*((1-m)*w i+x i*w i)
  have hf : Summable f := ((hs.mul_left (1-m)).add hx).mul_left _
  have hle (i : I) : f i≤Real.exp (x i)*w i := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x i-m)) (Real.exp_pos m).le
    rw [← Real.exp_add,show m+(x i-m)=x i by ring] at h
    exact (show f i=Real.exp m*(x i-m+1)*w i by unfold f; ring).le.trans
      (mul_le_mul_of_nonneg_right h (w0 i))
  have hh := hf.tsum_le_tsum hle hR
  change (∑' i,Real.exp m*((1-m)*w i+x i*w i))≤_ at hh
  rw [tsum_mul_left,Summable.tsum_add (hs.mul_left (1-m)) hx,tsum_mul_left,w1,x1] at hh
  have he : (1-m)*1+m=1 := by ring
  rw [he,mul_one] at hh
  exact hh

/-- Trace of the exponential of the genuine Hermitian compression is
bounded by the full positive heat trace. The finite orthonormal vectors
are in the maximal physical domain. Its proof reuses the full
occupation-basis resolution, not a trace on a pressure substitute. -/
theorem r102_gauge_compression_trace_le_full [Fintype F]
    (b : HilbertBasis I ℝ E) (e : I→ℝ) (t : ℝ)
    (hS : Summable (fun i=>Real.exp (-t*e i)))
    (u : F→(r102SpectralNumber b e).domain)
    (ho : Orthonormal ℝ (fun i=>(u i : E))) :
    (∑ i : F,Real.exp (-t*inner ℝ (u i:E) (r102SpectralNumber b e (u i))))≤
      ∑' j,Real.exp (-t*e j) := by
  let f (i : F) (j : I) := Real.exp (-t*e j)*(b.repr (u i:E) j)^2
  have w (j : I) : (∑ i : F,(b.repr (u i:E) j)^2)≤1 := by
    have h := ho.sum_inner_products_le (s:=Finset.univ) (b j)
    simpa only [HilbertBasis.repr_apply_apply,real_inner_comm (b j),
      Real.norm_eq_abs,sq_abs,b.orthonormal.norm_eq_one,one_pow] using h
  have hs (i : F) : Summable (f i) := by
    apply Summable.of_nonneg_of_le _ _ hS
    · intro j
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · intro j
      apply mul_le_of_le_one_right (Real.exp_pos _).le
      exact (Finset.single_le_sum (f:=fun k : F=>(b.repr (u k:E) j)^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans (w j)
  calc
    _ ≤ ∑ i : F, ∑' j,f i j := Finset.sum_le_sum (fun i _=>
      r102_gauge_exp_compression_one b e t hS (u i) (ho.norm_eq_one i))
    _ = ∑' j, ∑ i : F,f i j := by
      exact (Summable.tsum_finsetSum (fun i (_ : i∈Finset.univ)=>hs i)).symm
    _ ≤ _ := by
      apply (summable_sum (s:=Finset.univ) (fun i _=>hs i)).tsum_le_tsum _ hS
      intro j
      simp only [f,←Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (w j)

/-- A finite invariant compression of dimension 2^k is written in
its orthonormal Cube k basis. This is the exact unequal-duration
trace inequality for its possibly non-selfadjoint conjugated generator. -/
theorem r102_gauge_dyadic_two_pin_compression {k : ℕ} (L : SK.SpinMat k)
    {β t : ℝ} (hb : 0<β) (ht : t ∈ Set.Icc (0:ℝ) β) :
    SK.realTr (NormedSpace.exp (t • L)*NormedSpace.exp ((β-t) • star L)) ≤
      SK.realTr (NormedSpace.exp ((β/2) • (star L+L))) := by
  let a := 2*t/β
  have ha : a∈Set.Icc (0:ℝ) 2 := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) hb.le,(div_le_iff₀ hb).mpr ?_⟩
    linarith only [ht.2]
  have z := SK.trace_dyadic ((β/2) • L) ha
  have h1 : a*(β/2)=t := by
    unfold a
    field_simp [hb.ne']
  have h2 : (2-a)*(β/2)=β-t := by
    unfold a
    field_simp [hb.ne']
  rwa [star_smul,star_trivial,←smul_add,smul_smul,smul_smul,h1,h2] at z

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_exp_compression_one
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_compression_trace_le_full

#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_dyadic_two_pin_compression
