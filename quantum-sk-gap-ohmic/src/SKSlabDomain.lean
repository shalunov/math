module

public import SKSlabResolvent

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace lp ENNReal Topology
namespace SK.Slab18
open SK.PhysicalRenewal.Mehl
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 800000
theorem transpose (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    (sym : B.IsSymmetric) (eq : ∀ j, equation b d B (a j) (e j)) (i j : I) :
    a.repr (d i • b i - B (b i)) j = e j*a.repr (b i) j := by
  have h := eq j i
  rw [b.repr_apply_apply,b.repr_apply_apply] at h
  have hb : ⟪B (b i),a j⟫_ℝ = ⟪b i,B (a j)⟫_ℝ := sym _ _
  rw [a.repr_apply_apply,a.repr_apply_apply,inner_sub_right,real_inner_smul_right,
    real_inner_comm (b i) (a j), real_inner_comm (B (b i)) (a j),hb,h]
  ring

theorem orbit_bound (b : HilbertBasis I ℝ E) (d : I → ℝ) {A : ℝ} (lo : ∀ i,-A ≤ d i)
    {t : ℝ} (ht : 0 ≤ t) : ‖spectralOrbit b d lo t‖ ≤ Real.exp (A*t) := by
  exact (realSpectralHeat_norm_le b d lo (le_max_right t 0)).trans (by rw [max_eq_left ht,mul_comm])

theorem orbit_local (b : HilbertBasis I ℝ E) (d : I → ℝ) {A : ℝ} (lo : ∀ i,-A ≤ d i)
    (t : ℝ) : ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖spectralOrbit b d lo s‖ ≤ K := by
  have cont : Continuous (fun s : ℝ => Real.exp (max s 0*A)) := by fun_prop
  refine ⟨Real.exp (max t 0*A)+1,?_⟩
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds
    (lt_add_one (Real.exp (max t 0*A))))] with s hs
  exact (realSpectralHeat_norm_le b d lo (le_max_right s 0)).trans hs.le


/-- Integrated evolution tested on one frozen mode. The two eigenframes
need not agree, including on common or degenerate energies. -/
theorem basis_duhamel [CompleteSpace E] (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    (sym : B.IsSymmetric) (eq : ∀ j, equation b d B (a j) (e j))
    {C : ℝ} (hC : 0 ≤ C) (bot : ∀ i, -C ≤ e i)
    (i : I) {t : ℝ} (ht : 0 ≤ t) :
    spectralOrbit a e bot t (b i) = Real.exp (-t*d i) • b i +
      ∫ s in 0..t, Real.exp (-(t-s)*d i) • spectralOrbit a e bot s (B (b i)) := by
  let V := spectralOrbit a e bot
  let w (s : ℝ) := Real.exp (-(t-s)*d i)
  have cw : Continuous w := by unfold w; fun_prop
  let f (s : ℝ) := w s • V s (B (b i))
  have cf : Continuous f := cw.smul (spectralOrbit_continuous a e hC bot _)
  apply a.repr.injective
  apply lp.ext
  funext j
  let L : E →L[ℝ] ℝ := innerSL ℝ (a j)
  have hl (u : E) : L u = a.repr u j := (a.repr_apply_apply _ _).symm
  have mat : a.repr (B (b i)) j = (d i-e j)*a.repr (b i) j := by
    have h := transpose b a d e B sym eq i j
    rw [map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
    linarith
  let g (s : ℝ) := w s * Real.exp (-s*e j) * a.repr (b i) j
  have cg : Continuous g := by unfold g; fun_prop
  have diff (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt g (L (f s)) s := by
    have hd : HasDerivAt (fun r : ℝ => -(t-r)*d i) (d i) s := by
      simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg.mul_const (d i))
    have he : HasDerivAt (fun r : ℝ => -r*e j) (-e j) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const (e j))
    apply ((hd.exp.mul he.exp).mul_const (a.repr (b i) j)).congr_deriv
    unfold f w V
    rw [hl,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      spectralOrbit_repr,max_eq_left hs.1.le,mat]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cg.continuousOn diff
    ((L.continuous.comp cf).intervalIntegrable _ _)
  have h0 : g 0 = Real.exp (-t*d i)*a.repr (b i) j := by simp [g,w]
  have ht' : g t = Real.exp (-t*e j)*a.repr (b i) j := by simp [g,w]
  rw [ht',h0] at h
  rw [spectralOrbit_repr,max_eq_left ht,map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,
     Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _ = _ + a.repr (∫ s in 0..t, f s) j
  rw [←hl (∫ s in 0..t, f s),←L.intervalIntegral_comp_comm (cf.intervalIntegrable _ _)]
  change _ = _ + ∫ s in 0..t, L (f s)
  rw [h]
  ring

theorem duhamel [CompleteSpace E] (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    (sym : B.IsSymmetric) (eq : ∀ j, equation b d B (a j) (e j))
    {A C : ℝ} (hA : 0 ≤ A) (lo : ∀ i, -A ≤ d i) (hC : 0 ≤ C) (bot : ∀ i, -C ≤ e i)
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    spectralOrbit a e bot t x = spectralOrbit b d lo t x +
      ∫ s in 0..t, spectralOrbit b d lo (t-s) (B (spectralOrbit a e bot s x)) := by
  let V := spectralOrbit a e bot
  let U := spectralOrbit b d lo
  let f (s : ℝ) := U (t-s) (B (V s x))
  have cv (v : E) : Continuous (fun s => V s v) := spectralOrbit_continuous a e hC bot v
  have cf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s
    have c : Continuous (fun y : ℝ => t-y) := continuous_const.sub continuous_id
    obtain ⟨K,hK⟩ := orbit_local b d lo (t-s)
    exact strong_eval_tendsto (c.continuousAt.eventually hK)
      (fun y => ((spectralOrbit_continuous b d hA lo y).comp c).continuousAt)
      ((B.continuous.comp (cv x)).continuousAt)
  have sv (s : ℝ) (u v : E) : ⟪V s u,v⟫_ℝ = ⟪u,V s v⟫_ℝ :=
    realSpectralHeat_symmetric a e bot (le_max_right s 0) u v
  apply b.repr.injective
  apply lp.ext
  funext i
  let L (v : E) : E →L[ℝ] ℝ := innerSL ℝ v
  have hl (u : E) : L (b i) u = b.repr u i := (b.repr_apply_apply _ _).symm
  let g (s : ℝ) := Real.exp (-(t-s)*d i) • V s (B (b i))
  have cg : Continuous g := Continuous.smul (by fun_prop) (cv _)
  have h : L x (V t (b i)) = L x (Real.exp (-t*d i) • b i + ∫ s in 0..t, g s) :=
    congrArg (L x) (basis_duhamel b a d e B sym eq hC bot i ht)
  rw [map_add,map_smul,smul_eq_mul,←(L x).intervalIntegral_comp_comm (cg.intervalIntegrable _ _)] at h
  have hk : L x (V t (b i)) = b.repr (V t x) i := by
    rw [b.repr_apply_apply,real_inner_comm (V t x),sv]; rfl
  have hu : L x (b i) = b.repr x i := by
    rw [b.repr_apply_apply,real_inner_comm x]; rfl
  rw [hk,hu] at h
  change b.repr (V t x) i = b.repr (U t x + ∫ s in 0..t, f s) i
  rw [map_add,lp.coeFn_add,Pi.add_apply,←hl (∫ s in 0..t,f s),
    ←(L (b i)).intervalIntegral_comp_comm (cf.intervalIntegrable _ _),h]
  congr 1
  · exact (show b.repr (U t x) i = _ by
      unfold U; rw [spectralOrbit_repr,max_eq_left ht]).symm
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change L x (g s) = L (b i) (f s)
  unfold g f U
  rw [map_smul,smul_eq_mul,hl,spectralOrbit_repr,max_eq_left (sub_nonneg.mpr hs.2),
    b.repr_apply_apply]
  have hB : ⟪B (b i),V s x⟫_ℝ = ⟪b i,B (V s x)⟫_ℝ := sym _ _
  change _ * ⟪x,V s (B (b i))⟫_ℝ = _
  rw [real_inner_comm (V s (B (b i))),sv,hB]

def graph (b : HilbertBasis I ℝ E) (d : I → ℝ) (x y : E) : Prop :=
  ∀ i, b.repr y i = d i * b.repr x i

theorem graph_unique {b : HilbertBasis I ℝ E} {d : I → ℝ} {x y z : E}
    (h : graph b d x y) (k : graph b d x z) : y = z := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [h i,k i]

theorem on_basis (b : HilbertBasis I ℝ E) (d : I → ℝ) (i : I) :
    graph b d (b i) (d i • b i) := by
  classical
  intro j
  rw [map_smul,b.repr_self,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : j = i
  · rw [h]
  · rw [lp.single_apply_ne _ _ _ h,mul_zero,mul_zero]

theorem graph_symm {b : HilbertBasis I ℝ E} {d : I → ℝ} {x y z v : E}
    (h : graph b d x y) (k : graph b d z v) : ⟪y,z⟫_ℝ = ⟪x,v⟫_ℝ := by
  rw [←b.repr.inner_map_map,←b.repr.inner_map_map,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [Real.inner_apply,Real.inner_apply,h i,k i]
  ring

/-- Equality with the adjoint graph on the unrestricted ambient space. -/
theorem graph_adjoint (b : HilbertBasis I ℝ E) (d : I → ℝ) (x y : E) :
    graph b d x y ↔ ∀ z v, graph b d z v → ⟪z,y⟫_ℝ = ⟪v,x⟫_ℝ := by
  constructor
  · exact fun h _ _ k => (graph_symm k h).symm
  · intro h i
    rw [b.repr_apply_apply,b.repr_apply_apply,h _ _ (on_basis b d i),real_inner_smul_left]

def domain (b : HilbertBasis I ℝ E) (d : I → ℝ) : Submodule ℝ E where
  carrier := {x | ∃ y, graph b d x y}
  zero_mem' := ⟨0,by intro i; simp⟩
  add_mem' := by
    rintro x y ⟨z,hz⟩ ⟨v,hv⟩
    refine ⟨z+v,fun i => ?_⟩
    rw [map_add,map_add,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,hz i,hv i,mul_add]
  smul_mem' := by
    rintro r x ⟨z,hz⟩
    refine ⟨r • z,fun i => ?_⟩
    rw [map_smul,map_smul,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,hz i]
    ring

theorem domain_dense (b : HilbertBasis I ℝ E) (d : I → ℝ) : Dense (domain b d : Set E) := by
  have h : Submodule.span ℝ (Set.range b) ≤ domain b d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,on_basis b d i⟩
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono h

def ham (b : HilbertBasis I ℝ E) (d : I → ℝ) : E →ₗ.[ℝ] E where
  domain := domain b d
  toFun := {
    toFun := fun x => Classical.choose (show ∃ y, graph b d x y from x.2)
    map_add' := by
      intro x y
      have hs (u : domain b d) := Classical.choose_spec (show ∃ w, graph b d u w from u.2)
      apply graph_unique (hs (x+y))
      intro i
      change b.repr _ i = d i * b.repr ((x:E)+(y:E)) i
      rw [map_add,map_add,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,hs x i,hs y i,mul_add]
    map_smul' := by
      intro r x
      have hs (u : domain b d) := Classical.choose_spec (show ∃ w, graph b d u w from u.2)
      apply graph_unique (hs (r • x))
      intro i
      change b.repr _ i = d i * b.repr (r • (x:E)) i
      rw [map_smul,map_smul,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,hs x i,RingHom.id_apply]
      ring
  }

theorem ham_graph (b : HilbertBasis I ℝ E) (d : I → ℝ) (x : (ham b d).domain) :
    graph b d x (ham b d x) :=
  Classical.choose_spec (show ∃ y, graph b d x y from x.2)

theorem mode_graph (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    (eq : ∀ j, equation b d B (a j) (e j)) (j : I) :
    graph b d (a j) (e j • a j + B (a j)) := by
  intro i
  rw [map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq j i]
  ring

theorem perturb_graph (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    (sym : B.IsSymmetric) (eq : ∀ j, equation b d B (a j) (e j)) (x y : E) :
    graph a e x y ↔ graph b d x (y + B x) := by
  constructor
  · intro h i
    have hz := graph_symm (show graph a e (b i) (d i • b i - B (b i)) from
      transpose b a d e B sym eq i) h
    have hb : ⟪B (b i),x⟫_ℝ = ⟪b i,B x⟫_ℝ := sym _ _
    rw [inner_sub_left,real_inner_smul_left,hb] at hz
    rw [b.repr_apply_apply,b.repr_apply_apply,inner_add_right]
    linarith
  · intro h j
    have hz := graph_symm (mode_graph b a d e B eq j) h
    have hb : ⟪B (a j),x⟫_ℝ = ⟪a j,B x⟫_ℝ := sym _ _
    rw [inner_add_left,real_inner_smul_left,hb,inner_add_right] at hz
    rw [a.repr_apply_apply,a.repr_apply_apply]
    linarith

theorem domain_same (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    (sym : B.IsSymmetric) (eq : ∀ j, equation b d B (a j) (e j)) :
    (ham a e).domain = (ham b d).domain := by
  ext x
  change (∃ y, graph a e x y) ↔ ∃ z, graph b d x z
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_,(perturb_graph b a d e B sym eq x y).mp h⟩
  · rintro ⟨z,h⟩
    refine ⟨z-B x,(perturb_graph b a d e B sym eq x _).mpr ?_⟩
    rwa [sub_add_cancel]

variable {σ κ : Type}
abbrev Hilb (κ : Type) := lp (fun _ : κ => ℝ) 2

theorem memsq (x : κ → ℝ) : Memℓp x 2 ↔ Summable (fun k => (x k)^2) := by
  rw [memℓp_gen_iff (by simp : 0<(2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,← Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
    Real.norm_eq_abs,sq_abs]

def slice (i : σ) (x : Hilb (σ × κ)) : Hilb κ :=
  ⟨fun k => x (i,k), (memsq _).mpr (((memsq _).mp (lp.memℓp x)).comp_injective
    (i:=Prod.mk i) (fun _ _ h => congrArg Prod.snd h))⟩

def place [Fintype σ] [DecidableEq σ] (i : σ) (x : Hilb κ) : Hilb (σ × κ) :=
  ⟨fun z => if z.1=i then x z.2 else 0, (memsq _).mpr (by
    rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
    refine ⟨fun j => ?_,(hasSum_fintype _).summable⟩
    by_cases h : j=i
    · simpa only [if_pos h] using (memsq _).mp (lp.memℓp x)
    · simp [h])⟩

variable [Fintype σ] [DecidableEq σ]

theorem place_at (i j : σ) (x : Hilb κ) (k : κ) :
    place i x (j,k) = if j=i then x k else 0 := rfl

theorem place_inner (i : σ) (x : Hilb κ) (v : Hilb (σ × κ)) :
    ⟪place i x,v⟫_ℝ = ⟪x,slice i v⟫_ℝ := by
  rw [lp.inner_eq_tsum,(lp.summable_inner (𝕜:=ℝ) (place i x) v).tsum_prod,tsum_eq_single i,
    lp.inner_eq_tsum]
  · apply tsum_congr
    intro k
    rw [place_at,if_pos rfl]
    rfl
  · intro j hj
    simp [place_at,hj]

theorem same_slice (i : σ) (x : Hilb κ) : slice i (place i x) = x := by
  apply lp.ext
  funext k
  exact if_pos rfl

theorem other_slice (i j : σ) (h : i ≠ j) (x : Hilb κ) : slice i (place j x) = 0 := by
  apply lp.ext
  funext k
  exact if_neg h

variable [DecidableEq κ]

def sector (U : σ → Hilb κ ≃ₗᵢ[ℝ] Hilb κ) (p : σ × κ) :=
  place p.1 (U p.1 (lp.single 2 p.2 1))

theorem sector_orth (U : σ → Hilb κ ≃ₗᵢ[ℝ] Hilb κ) :
    Orthonormal ℝ (sector U) := by
  rw [orthonormal_iff_ite]
  rintro ⟨s,q⟩ ⟨t,p⟩
  unfold sector
  simp only [place_inner]
  by_cases h : s=t
  · subst t
    rw [same_slice,(U s).inner_map_map,lp.inner_single_left,Real.inner_apply]
    by_cases hp : q=p
    · subst p; simp
    · simp [hp]
  · rw [other_slice _ _ h,inner_zero_right]
    simp [h]

theorem sector_total (U : σ → Hilb κ ≃ₗᵢ[ℝ] Hilb κ) :
    (Submodule.span ℝ (Set.range (sector U)))ᗮ=⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  have h (s : σ) : (U s).symm (slice s v) = 0 := by
    apply lp.ext
    funext k
    have h' := (Submodule.mem_orthogonal _ _).mp hv _
      (Submodule.subset_span (Set.mem_range_self (f:=sector U) (s,k)))
    change ⟪place s (U s (lp.single 2 k 1)),v⟫_ℝ=0 at h'
    rw [place_inner,←(U s).symm.inner_map_map,(U s).symm_apply_apply,lp.inner_single_left,
      Real.inner_apply,one_mul] at h'
    exact h'
  apply lp.ext
  funext p
  have h0 : slice p.1 v = 0 := (U p.1).symm.injective (by rw [h,map_zero])
  exact congrArg (fun z : Hilb κ => z p.2) h0

def blocks (U : σ → Hilb κ ≃ₗᵢ[ℝ] Hilb κ) : HilbertBasis (σ × κ) ℝ (Hilb (σ × κ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (sector_orth U) (sector_total U)

theorem blocks_at (U : σ → Hilb κ ≃ₗᵢ[ℝ] Hilb κ) (i : σ) (k : κ) :
    blocks U (i,k) = place i (U i (lp.single 2 k 1)) := by
  rw [blocks,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

theorem blocks_repr (U : σ → Hilb κ ≃ₗᵢ[ℝ] Hilb κ) (i : σ) (k : κ)
    (x : Hilb (σ × κ)) :
    (blocks U).repr x (i,k) = (U i).symm (slice i x) k := by
  rw [HilbertBasis.repr_apply_apply,blocks_at,place_inner,←(U i).symm.inner_map_map,
    (U i).symm_apply_apply,lp.inner_single_left,Real.inner_apply,one_mul]

/-- Transfer of all coordinate equations from an eigenbasis to the full
operator domain, for rows continuous as functionals on the ambient space. -/
theorem graph_row (b : HilbertBasis I ℝ E) (d : I → ℝ) (r s : E →L[ℝ] ℝ)
    (h : ∀ i, r (b i) = d i * s (b i)) {x y : E} (hg : graph b d x y) : r x = s y := by
  apply ((b.hasSum_repr x).mapL r).unique
  convert! (b.hasSum_repr y).mapL s using 1
  funext i
  rw [map_smul,map_smul,h,hg i,smul_eq_mul,smul_eq_mul]
  ring

theorem heat_add (a : HilbertBasis I ℝ E) (e : I → ℝ) {C : ℝ} (h : ∀i, -C ≤ e i)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (spectralOrbit a e h t).comp (spectralOrbit a e h s) = spectralOrbit a e h (t+s) := by
  apply ContinuousLinearMap.ext
  intro x
  apply a.repr.injective
  apply lp.ext
  funext i
  rw [ContinuousLinearMap.comp_apply,spectralOrbit_repr,spectralOrbit_repr,spectralOrbit_repr,
    max_eq_left ht,max_eq_left hs,max_eq_left (add_nonneg ht hs),←mul_assoc,←Real.exp_add,
    neg_add,add_mul]

theorem heat_graph (a : HilbertBasis I ℝ E) (e : I → ℝ) {C : ℝ} (h : ∀i, -C ≤ e i)
    {x y : E} (hxy : graph a e x y) (t : ℝ) :
    graph a e (spectralOrbit a e h t x) (spectralOrbit a e h t y) := by
  intro i
  rw [spectralOrbit_repr,spectralOrbit_repr,hxy i]
  ring

/-- Constructive bounded perturbation, with both an actual complete
eigenframe and the strong variation of constants formula on every vector. -/
theorem heat_perturbation [CompleteSpace E] [Countable I] [Infinite I]
    (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E) (sym : B.IsSymmetric)
    {A : ℝ} (ha : 0 ≤ A) (lo : ∀ i, -A ≤ d i)
    (tr : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t*d i))) :
    ∃ (a : HilbertBasis I ℝ E) (e : I → ℝ) (lowerE : ∀ j, -(A+‖B‖) ≤ e j),
      let T := spectralOrbit a e lowerE
      let F := spectralOrbit b d lo
      (∀ j, equation b d B (a j) (e j)) ∧
      (∀ t, 0 < t → Summable (fun j => Real.exp (-t * e j))) ∧
      (ham a e).domain = (ham b d).domain ∧
      (∀ x y, graph a e x y ↔ graph b d x (y+B x)) ∧
      (∀ x y, graph a e x y ↔ ∀ z v, graph a e z v → ⟪z,y⟫_ℝ = ⟪v,x⟫_ℝ) ∧
      (∀ x, T 0 x = x) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → (T t).comp (T s) = T (t+s)) ∧
      (∀ x, Continuous (fun t => T t x)) ∧
      (∀ x t, 0 ≤ t → T t x = F t x + ∫ s in 0..t, F (t-s) (B (T s x))) := by
  obtain ⟨a,e,h,l,q⟩ := reindex b d B sym lo tr
  have hc := add_nonneg ha (norm_nonneg B)
  exact ⟨a,e,l,h,q,domain_same b a d e B sym h,perturb_graph b a d e B sym h,graph_adjoint a e,
    spectralOrbit_zero a e l, fun _ _ ht hs => heat_add a e l ht hs,
    spectralOrbit_continuous a e hc l, fun x _ ht => duhamel b a d e B sym h ha lo hc l x ht⟩
end SK.Slab18

-- REPORTS
#check SK.Slab18.transpose
#print axioms SK.Slab18.transpose
#check SK.Slab18.orbit_bound
#print axioms SK.Slab18.orbit_bound
#check SK.Slab18.orbit_local
#print axioms SK.Slab18.orbit_local
#check SK.Slab18.basis_duhamel
#print axioms SK.Slab18.basis_duhamel
#check SK.Slab18.duhamel
#print axioms SK.Slab18.duhamel
#check SK.Slab18.graph_unique
#print axioms SK.Slab18.graph_unique
#check SK.Slab18.on_basis
#print axioms SK.Slab18.on_basis
#check SK.Slab18.graph_symm
#print axioms SK.Slab18.graph_symm
#check SK.Slab18.graph_adjoint
#print axioms SK.Slab18.graph_adjoint
#check SK.Slab18.domain_dense
#print axioms SK.Slab18.domain_dense
#check SK.Slab18.ham_graph
#print axioms SK.Slab18.ham_graph
#check SK.Slab18.mode_graph
#print axioms SK.Slab18.mode_graph
#check SK.Slab18.perturb_graph
#print axioms SK.Slab18.perturb_graph
#check SK.Slab18.domain_same
#print axioms SK.Slab18.domain_same
#check SK.Slab18.memsq
#print axioms SK.Slab18.memsq
#check SK.Slab18.place_at
#print axioms SK.Slab18.place_at
#check SK.Slab18.place_inner
#print axioms SK.Slab18.place_inner
#check SK.Slab18.same_slice
#print axioms SK.Slab18.same_slice
#check SK.Slab18.other_slice
#print axioms SK.Slab18.other_slice
#check SK.Slab18.sector_orth
#print axioms SK.Slab18.sector_orth
#check SK.Slab18.sector_total
#print axioms SK.Slab18.sector_total
#check SK.Slab18.blocks_at
#print axioms SK.Slab18.blocks_at
#check SK.Slab18.blocks_repr
#print axioms SK.Slab18.blocks_repr
#check SK.Slab18.graph_row
#print axioms SK.Slab18.graph_row
#check SK.Slab18.heat_add
#print axioms SK.Slab18.heat_add
#check SK.Slab18.heat_graph
#print axioms SK.Slab18.heat_graph
#check SK.Slab18.heat_perturbation
#print axioms SK.Slab18.heat_perturbation
