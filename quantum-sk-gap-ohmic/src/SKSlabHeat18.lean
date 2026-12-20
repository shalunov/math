module

public import SKR102ActualCubeDuhamelTraceExchange
public import Mathlib.Data.Fin.Tuple.Basic
public import SKR102TwoSlabNormalized
public import SKSlabOriginal
public import SKR102OriginalUnperturbedSlabChecked
public import SKVolterraSeries

@[expose] public section


noncomputable section
open Micro Set Filter MeasureTheory
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology
namespace SK.Slab18
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {J : Type} [Fintype J] [DecidableEq J]

/-- At occupation zero this branch of the creation matrix is zero.
The updated index is read with natural subtraction, exactly as in coord. -/
theorem create_row {Ω : J → ℝ} (hw : ∀ i, 0 < Ω i) (i : J)
    (u : SKFock.bathDomain Ω) (p : J → ℕ) :
    SKFock.createOn Ω hw i u (false,p) =
    Real.sqrt (p i : ℝ) * (u : SKFock.Fock J) (false,Function.update p i (p i-1)) := by
  rw [SKFock.createOn_at]
  unfold SKFock.raise
  by_cases h : p i = 0
  · simp [h]
  · simp [h,SKFock.down]

theorem zero_flip_row {Ω : J → ℝ} (hw : ∀ i, 0 < Ω i) (f : J → ℝ)
    (u : SKFock.bathDomain Ω) (p : J → ℕ) :
    SKFock.coupled Ω hw 0 f u (false,p) =
    (∑ i, Ω i * (p i : ℝ)) * (u : SKFock.Fock J) (false,p) +
    ∑ i, f i * (Real.sqrt (p i : ℝ) * (u : SKFock.Fock J) (false,Function.update p i (p i-1)) +
      Real.sqrt ((p i : ℝ)+1) * (u : SKFock.Fock J) (false,Function.update p i (p i+1))) := by
  change (SKFock.bathAction Ω u + SKFock.perturbation Ω hw 0 f u) (false,p) = _
  simp only [SKFock.perturbation,neg_zero,zero_smul,zero_add,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [SKFock.spinZ_at, show SKFock.spinSign (false,p) = 1 from rfl,one_mul]
  simp only [lp.coeFn_add,Pi.add_apply,create_row,SKFock.destroyOn_at]
  rfl

theorem actual_sector_row {Ω : J → ℝ} (hw : ∀ i, 0 < Ω i) (f : J → ℝ)
    (k p : J → ℕ) :
    let v := fockWeyl (physicalSpinShift Ω f false) (lp.single 2 k (1:ℝ))
    (∑ i, Ω i * (p i : ℝ)) * v p +
    ∑ i, f i * (Real.sqrt (p i : ℝ) * v (Function.update p i (p i-1)) +
      Real.sqrt ((p i : ℝ)+1) * v (Function.update p i (p i+1))) =
    drivenEigenvalue Ω f (false,k) * v p := by
  intro v
  obtain ⟨u,hu,he⟩ := originalDrivenBasis_eigen hw f (false,k)
  have hb (r : J → ℕ) : originalDrivenBasis Ω f (false,k) (false,r) = v r := by
    rw [originalDrivenBasis_at,drivenMode,displacedSpin,originalSpinPlaceL_apply,originalSpinPlace_at]
    simp [v]
  have h := zero_flip_row hw f u p
  rw [he] at h
  simp only [hu,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hb] at h
  exact h.symm

variable {n m : ℕ}
def rates (n : ℕ) (w : Fin (m+1) → ℝ) (j : Mode n m) := w j.2

def drive (n : ℕ) (β : ℝ) (a w : Fin (m+1) → ℝ) (c : ℝ) (j : Mode n m) :=
  Next17.coupling β (a j.2) (w j.2) * (if j.2=0 then c else 1)

theorem rate_pos {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) (j : Mode n m) :
    0 < rates n w j := hw _

def slabFrame (β : ℝ) (a w : Fin (m+1) → ℝ) (c : ℝ) (n : ℕ) : Frame17 n m :=
  r102OriginalUnperturbedSlabBasis (rates n w) (drive n β a w c) Prod.fst

def slabEnergy (β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ) (c : ℝ) :=
  r102OriginalUnperturbedSlabEnergy (rates n w) (drive n β a w c) (energy g)

def slabFloor (β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ) (c : ℝ) :=
  r102OriginalSlabBound (rates n w) (drive n β a w c) (energy g)

theorem driven_spectral (β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ)
    (hw : ∀ i, 0 < w i) (c : ℝ) :
    spectral 0 β g a w c (slabFrame β a w c n) (slabEnergy β g a w c) := by
  let Ω := rates n w
  let f := drive n β a w c
  have ho : ∀ j, 0 < Ω j := rate_pos hw
  refine ⟨⟨_,r102_original_unperturbed_slab_energy_floor ho f (energy g)⟩,
    fun _ ht => (r102_original_unperturbed_slab_partition ho f (energy g) ht).1,?_⟩
  rintro ⟨x,k⟩ y p
  unfold slabFrame slabEnergy
  rw [r102_original_unperturbed_slab_basis_at,
    r102_original_unperturbed_slab_energy_exact _ _ _ (Prod.fst : Mode n m → Fin n)]
  by_cases hy : y=x
  · subst y
    let F := r102OriginalSectorCoupling f Prod.fst x
    have h := actual_sector_row ho F k p
    have hf (j : Mode n m) : signed (x j.1) * Next17.coupling β (a j.2) (w j.2) *
        (if j.2=0 then c else 1) = F j := by rw [mul_assoc]; rfl
    simp only [coord,zero_mul,sub_zero,r102_cube_bath_section_at,if_true,hf]
    rw [add_mul,add_assoc,add_mul]
    exact congrArg (fun r => energy g x * r102OriginalSlabSectorWeyl Ω f Prod.fst x (lp.single 2 k 1) p + r) h
  · simp [coord,r102_cube_bath_section_at,hy]

/-- The graph representation is the maximal self-adjoint number operator
on the same Hilbert space used by the unperturbed heat. -/
theorem native_graph {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis I ℝ E) (d : I → ℝ) :
    ham b d = r102SpectralNumber b d := by
  have h (x : (r102SpectralNumber b d).domain) :
      graph b d x (r102SpectralNumber b d x) := r102_spectral_number_repr _ _ _
  have inc : r102SpectralNumber b d ≤ ham b d := by
    refine ⟨fun x hx => ⟨_,h ⟨x,hx⟩⟩,?_⟩
    intro x y e
    have hx := h x
    rw [e] at hx
    exact graph_unique hx (ham_graph b d y)
  apply le_antisymm _ inc
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hx
    change Memℓp (fun i => d i * b.repr x i) 2
    rw [show (fun i => d i * b.repr x i) = ⇑(b.repr y) from funext (fun i => (hy i).symm)]
    exact (b.repr y).property
  · intro x y e
    have hx := ham_graph b d x
    rw [e] at hx
    exact graph_unique hx (h y)
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Absolute convergence, including at time zero. -/
theorem dyson_bound (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (ha : 0 ≤ A) (lo : ∀ i, -A ≤ d i) (x : E) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖dysonWord (spectralOrbit b d lo) B x k t‖ ≤
      Real.exp (A*t)*‖x‖*((‖B‖*t)^k/(k.factorial:ℝ)) := by
  rw [← volterraIterate_bare]
  have hD := spectralOrbit_continuous b d ha lo
  have hL := orbit_local b d lo
  refine volterraIterate_le (B:=B) (β:=t) (f:=fun s => spectralOrbit b d lo s x)
    (fun s hs => ((spectralOrbit b d lo s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (orbit_bound b d lo hs.1) (norm_nonneg _)))
    (fun _ hs => orbit_bound b d lo hs.1) ?_ k t ⟨ht,le_rfl⟩
  intro n s _
  exact (volterra_integrand_continuous hD hL
    (volterraIterate_continuous hD hL (hD x) n) s).intervalIntegrable _ _

omit [CompleteSpace E] in
theorem dyson_abs (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (ha : 0 ≤ A) (lo : ∀ i, -A ≤ d i) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k => ‖dysonWord (spectralOrbit b d lo) B x k t‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (dyson_bound b d B ha lo x ht)
    ((Real.summable_pow_div_factorial (‖B‖*t)).mul_left _)

theorem ordered_sum (b a : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (hA : 0 ≤ A) (lo : ∀ i, -A ≤ d i) (bot : ∀ i, -(A+‖B‖) ≤ e i)
    (eq : ∀ x t, 0 ≤ t → spectralOrbit a e bot t x = spectralOrbit b d lo t x +
      ∫ s in 0..t, spectralOrbit b d lo (t-s) (B (spectralOrbit a e bot s x)))
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => dysonWord (spectralOrbit b d lo) B x k t) (spectralOrbit a e bot t x) := by
  have hc := add_nonneg hA (norm_nonneg B)
  have bd (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖spectralOrbit b d lo s‖ ≤ Real.exp ((A+‖B‖)*s) :=
    (orbit_bound b d lo hs.1).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hs.1))
  have h := volterra_series (B:=B) (R:=‖x‖) ht (spectralOrbit_continuous b d hA lo)
    (orbit_local b d lo) (spectralOrbit_continuous b d hA lo x)
    (spectralOrbit_continuous a e hc bot x) bd
    (fun s hs => ((spectralOrbit b d lo s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (bd s hs) (norm_nonneg _)))
    (fun s hs => ((spectralOrbit a e bot s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (orbit_bound a e bot hs.1) (norm_nonneg _)))
    (fun s hs => eq x s hs.1)
  simp only [volterraIterate_bare] at h
  rw [h]
  exact (dyson_abs b d B hA lo x ht).of_norm.hasSum

/-- Exact full-space heat of the original slab. The displacement frame
and its graph domain are the ones used by the common spatial realization.
No limit in the number of occupation states occurs. -/
theorem full_heat (hn : 0<n) (Γ β : ℝ) (g : Sample n)
    (a w : Fin (m+1) → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ) :
    let B := insert n m Γ
    let f := drive n β a w c
    let D := r102OriginalUnperturbedSlabD (rates n w) f Prod.fst (energy g)
    let F := r102OriginalUnperturbedSlabHeat (rate_pos hw) f Prod.fst (energy g)
    ∃ (u : Frame17 n m) (e : Index n m → ℝ)
        (l : ∀ j, -(slabFloor β g a w c+‖B‖) ≤ e j),
      let T := spectralOrbit u e l
      spectral Γ β g a w c u e ∧ IsSelfAdjoint (ham u e) ∧
      (ham u e).domain = D.domain ∧
      (∀ (x : (ham u e).domain) (y : D.domain), (x : Space n m) = y →
        ham u e x = D y - B x) ∧
      (∀ x : (ham u e).domain, ∀ s p, ham u e x (s,p) = coord Γ β g a w c x s p) ∧
      (∀ x, T 0 x = x) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → (T t).comp (T s) = T (t+s)) ∧
      (∀ x, Continuous (fun t => T t x)) ∧
      (∀ x t, 0 ≤ t → T t x = F t x + ∫ s in 0..t, F (t-s) (B (T s x))) ∧
      (∀ x t, 0 ≤ t → HasSum (fun k => dysonWord F B x k t) (T t x)) ∧
      (∀ x t, 0 ≤ t → Summable (fun k => ‖dysonWord F B x k t‖)) := by
  intro B f D F
  let b := slabFrame β a w c n
  let d := slabEnergy β g a w c
  have hw' : ∀ j, 0 < rates n w j := rate_pos hw
  have ha : 0 ≤ slabFloor β g a w c := r102_original_slab_bound_nonneg hw' f (energy g)
  have lo : ∀ j, -slabFloor β g a w c ≤ d j := r102_original_unperturbed_slab_energy_floor hw' f _
  obtain ⟨u,e,l,spec,sa,_,dom,h,row,z,ad,ct,eq⟩ :=
    original_evolution hn Γ β g a w c b d ha lo (driven_spectral β g a w hw c)
  refine ⟨u,e,l,spec,sa,?_,?_,row,z,ad,ct,eq,fun x _ ht =>
    ordered_sum b u d e B ha lo l eq x ht,fun x _ ht => dyson_abs b d B ha lo x ht⟩
  · rw [dom,native_graph]; rfl
  · intro x y ex
    have hg := (h _ _).mp (ham_graph u e x)
    rw [ex] at hg
    have hy : graph b d y (D y) := r102_spectral_number_repr b d y
    rw [eq_sub_iff_add_eq,ex]
    exact graph_unique hg hy

theorem partition_pos (e : Index n m → ℝ) (β : ℝ)
    (h : Summable (r102SlabEigenWeight e β)) : 0 < ∑' i,r102SlabEigenWeight e β i :=
  (Real.exp_pos _).trans_le (h.le_tsum ((fun _ => false),fun _ => 0)
    (fun _ _ => Real.exp_nonneg _))

/-- Identification in the order used for the chronological operator
product. The two eigenframes may use unrelated coordinates at degeneracies. -/
theorem mixed_hasSum (a b ref : Frame17 n m) (e f : Index n m → ℝ)
    {A B β s : ℝ} (l : ∀ i,-A ≤ e i) (k : ∀ i,-B ≤ f i)
    (h : ∀ t, 0 < t → Summable (r102SlabEigenWeight e t))
    (g : ∀ t, 0 < t → Summable (r102SlabEigenWeight f t)) (hs : 0<s) (ht : s<β) :
    HasSum (mixedWeight β s a b e f)
      (∑' i, ⟪ref i,spectralOrbit b f k (β-s) (spectralOrbit a e l s (ref i))⟫_ℝ) := by
  have hβ := hs.trans ht
  have hp := sub_pos.mpr ht
  let U := realSpectralHeat a e l hs.le
  let V := realSpectralHeat b f k hp.le
  have h₀ : hsMass a U ≠ ⊤ := by
    unfold U
    rw [realSpectralHeat_basis_mass,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (h _ (add_pos hs hs))]
    exact ENNReal.ofReal_ne_top
  have h₁ : hsMass a V ≠ ⊤ := by
    unfold V
    rw [realSpectralHeat_basis_mass,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (g _ (add_pos hp hp))]
    exact ENNReal.ofReal_ne_top
  have he (v : Space n m) :
      ⟪v,spectralOrbit b f k (β-s) (spectralOrbit a e l s v)⟫_ℝ = ⟪v,U (V v)⟫_ℝ := by
    simp only [spectralOrbit,max_eq_left hp.le,max_eq_left hs.le]
    change ⟪v,V (U v)⟫_ℝ = _
    calc
      _ = ⟪V v,U v⟫_ℝ := (realSpectralHeat_symmetric b f k hp.le v (U v)).symm
      _ = ⟪U v,V v⟫_ℝ := real_inner_comm _ _
      _ = _ := realSpectralHeat_symmetric a e l hs.le v (V v)
  let D := r102TwoSlabDiag a b e f l k hs.le hp.le
  have sd : Summable D := (r102_actual_ordered_two_slab_trace_holder a b e f l k hβ
    ⟨hs.le,ht.le⟩ (h β hβ) (g β hβ) (partition_pos e β (h β hβ)) (partition_pos f β (g β hβ))).1
  have row (i : Index n m) : HasSum (fun j => mixedWeight β s a b e f (i,j)) (D i) := by
    have hi (v : Space n m) : ⟪a i,U v⟫_ℝ = Real.exp (-s*e i)*⟪a i,v⟫_ℝ := by
      simpa only [HilbertBasis.repr_apply_apply] using realSpectralHeat_repr a e l hs.le v i
    change HasSum _ ⟪a i,U (V (a i))⟫_ℝ
    rw [hi,r102_slab_spectral_quad b f k hp.le]
    simpa only [mixedWeight,mul_assoc] using
      (r102_slab_spectral_quad_summable b f k hp.le (a i)).hasSum.mul_left (Real.exp (-s*e i))
  have st : Summable (mixedWeight β s a b e f) := by
    apply (summable_prod_of_nonneg (fun ij => by unfold mixedWeight; positivity)).mpr
    exact ⟨fun i => (row i).summable,sd.congr fun i => (row i).tsum_eq.symm⟩
  simp_rw [he]
  rw [←actual_hs_product_trace_basis_irrel a ref U V h₀ h₁]
  have et : (∑' z,mixedWeight β s a b e f z) = ∑' i,D i := by
    rw [st.tsum_prod]
    exact tsum_congr (fun i => (row i).tsum_eq)
  exact et ▸ st.hasSum
end SK.Slab18
end

noncomputable section
open Micro Set Filter MeasureTheory
open SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology
namespace SK.Slab18
set_option maxHeartbeats 1500000
variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J] {N k : ℕ}

theorem read_cont {Y : Type} [TopologicalSpace Y] (D : ℝ → E →L[ℝ] E)
    (hd : ∀ v, Continuous (fun t => D t v))
    (hb : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖ ≤ K)
    {d : Y → ℝ} (h : Continuous d) {v : Y → E} (hc : Continuous v) :
    Continuous (fun y => D (d y) (v y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨K,hK⟩ := hb (d y)
  exact strong_eval_tendsto (h.continuousAt.eventually hK)
    (fun x => ((hd x).comp h).continuousAt) hc.continuousAt

theorem heat_word_cont {Y : Type} [TopologicalSpace Y] (D : ℝ → E →L[ℝ] E)
    (hd : ∀ v, Continuous (fun t => D t v))
    (hb : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖ ≤ K)
    (d : Y → ℕ → ℝ) (h : ∀ i, Continuous (fun y => d y i))
    (X : ℕ → E →L[ℝ] E) (n : ℕ) {v : Y → E} (hc : Continuous v) :
    Continuous (fun y => r102IndexedHeatWord (fun i => D (d y i)) X n (v y)) := by
  induction n with
  | zero => exact read_cont D hd hb (h 0) hc
  | succ n ih => exact read_cont D hd hb (h (n+1)) ((X (n+1)).continuous.comp ih)

theorem clock_cont {Y : Type} [TopologicalSpace Y]
    (d : Y → Fin (k+1) → ℝ) (h : Continuous d) (i : ℕ) :
    Continuous (fun y => r102TraceClockExtend (d y) i) := by
  by_cases hi : i < k+1
  · simp only [r102TraceClockExtend,dif_pos hi]
    exact (continuous_apply _).comp h
  · simp only [r102TraceClockExtend,dif_neg hi]
    exact continuous_const

theorem actual_cont {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} (hC : 0≤C) {off₀ off₁ : Cube N→ℝ}
    (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (Γ β : ℝ) (p : ℕ×ℕ) (q : I) :
    Continuous (Function.uncurry (r102CubeTraceIntegrand hΩ a b₀ b₁ H₀ H₁ X Γ β p q)) := by
  unfold Function.uncurry r102CubeTraceIntegrand
  apply continuous_const.mul
  apply continuous_finsetSum
  intro w _
  apply Continuous.div_const
  apply continuous_const.inner
  have h₀ := r102_walsh_bath_energy_floor hΩ H₀
  have h₁ := r102_walsh_bath_energy_floor hΩ H₁
  let Y := (Fin (p.1+1) → ℝ) × (Fin (p.2+1) → ℝ)
  have f := heat_word_cont (Y:=Y) (r102SpinBathSlabHeat hΩ b₀ H₀)
    (spectralOrbit_continuous b₀ _ hC h₀) (orbit_local b₀ _ h₀)
    (fun y => r102TraceClockExtend y.1) (clock_cont _ continuous_fst)
    (r102TraceLabelInsertions X w.1) p.1 (continuous_const (y:=a q))
  exact heat_word_cont (Y:=Y) (r102SpinBathSlabHeat hΩ b₁ H₁)
    (spectralOrbit_continuous b₁ _ hC h₁) (orbit_local b₁ _ h₁)
    (fun y => r102TraceClockExtend y.2) (clock_cont _ continuous_snd)
    (r102TraceLabelInsertions X w.2) p.2 f

/-- The labels are ordered by time. Label zero is inserted just after
gap zero. The last label sits before the last free gap. -/
theorem labelled_prefix (D : ℕ → E →L[ℝ] E) (X : Fin N → E →L[ℝ] E)
    (w : Fin k → Fin N) (j : Fin N) (l : ℕ) (hl : l ≤ k) :
    r102IndexedHeatWord D (r102TraceLabelInsertions X (Fin.snoc w j)) l =
    r102IndexedHeatWord D (r102TraceLabelInsertions X w) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [r102IndexedHeatWord,r102IndexedHeatWord,ih (by omega)]
    have h : r102TraceLabelInsertions X (Fin.snoc w j) (l+1) =
        r102TraceLabelInsertions X w (l+1) := by
      unfold r102TraceLabelInsertions
      rw [dif_pos (by omega),dif_pos (by omega)]
      exact congrArg X (Fin.snoc_castSucc (α:=fun _ : Fin (k+1) => Fin N) j w (⟨l,by omega⟩ : Fin k))
    rw [h]

theorem labelled_snoc (D : ℕ → E →L[ℝ] E) (X : Fin N → E →L[ℝ] E)
    (w : Fin k → Fin N) (j : Fin N) (x : E) :
    r102IndexedHeatWord D (r102TraceLabelInsertions X (Fin.snoc w j)) (k+1) x =
    D (k+1) (X j (r102IndexedHeatWord D (r102TraceLabelInsertions X w) k x)) := by
  rw [r102IndexedHeatWord,labelled_prefix D X w j _ le_rfl]
  have h : r102TraceLabelInsertions X (Fin.snoc w j) (k+1) = X j := by
    unfold r102TraceLabelInsertions
    rw [dif_pos (by omega)]
    exact congrArg X (Fin.snoc_last (α:=fun _ : Fin (k+1) => Fin N) j w)
  rw [h]; rfl

theorem labels_sum (D : ℕ → E →L[ℝ] E) (X : Fin N → E →L[ℝ] E)
    (Γ : ℝ) (x : E) (k : ℕ) :
    r102IndexedHeatWord D (fun _ => Γ • ∑ i,X i) k x =
      Γ^k • ∑ w : Fin k → Fin N, r102IndexedHeatWord D (r102TraceLabelInsertions X w) k x := by
  induction k with
  | zero => simp [r102IndexedHeatWord]
  | succ k ih =>
    let e : Fin N × (Fin k → Fin N) ≃ (Fin (k+1) → Fin N) :=
      Fin.snocEquiv (fun _ => Fin N)
    rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
    have he (j : Fin N) (w : Fin k → Fin N) : e (j,w) = Fin.snoc w j := rfl
    simp only [he,labelled_snoc]
    rw [r102IndexedHeatWord]
    simp only [ContinuousLinearMap.comp_apply,ih]
    simp only [smul_apply,
      sum_apply,map_smul,map_sum,Finset.smul_sum,pow_succ,mul_smul]
    rw [Finset.sum_comm]

theorem clock_word_prefix (D : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E)
    (d : Fin (k+1) → ℝ) (a : ℝ) (l : ℕ) (hl : l ≤ k) :
    r102IndexedHeatWord (fun i => D (r102TraceClockExtend (Fin.snoc d a) i)) (fun _ => B) l =
    r102IndexedHeatWord (fun i => D (r102TraceClockExtend d i)) (fun _ => B) l := by
  have f (i : ℕ) (hi : i≤k) : r102TraceClockExtend (Fin.snoc d a) i = r102TraceClockExtend d i := by
    unfold r102TraceClockExtend
    rw [dif_pos (by omega),dif_pos (by omega)]
    exact Fin.snoc_castSucc (α:=fun _ : Fin (k+1+1) => ℝ) a d (⟨i,by omega⟩ : Fin (k+1))
  induction l with
  | zero => simp only [r102IndexedHeatWord,f 0 (Nat.zero_le k)]
  | succ l ih => rw [r102IndexedHeatWord,r102IndexedHeatWord,f _ hl,ih (by omega)]

theorem gap_to_indexed (D : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E) (x : E)
    (k : ℕ) (d : Fin (k+1) → ℝ) :
    gapWord D B x k d =
      r102IndexedHeatWord (fun i => D (r102TraceClockExtend d i)) (fun _ => B) k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨⟨a,d⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (k+1+1) => ℝ)).surjective d
    change gapWord D B x (k+1) (Fin.snoc d a) =
      r102IndexedHeatWord (fun i => D (r102TraceClockExtend (Fin.snoc d a) i)) (fun _ => B) (k+1) x
    rw [gapWord_snoc,ih,r102IndexedHeatWord,clock_word_prefix D B d a _ le_rfl]
    have h : r102TraceClockExtend (Fin.snoc d a) (k+1) = a := by
      unfold r102TraceClockExtend
      rw [dif_pos (by omega)]
      exact Fin.snoc_last (α:=fun _ : Fin (k+1+1) => ℝ) a d
    rw [h]; rfl

theorem collapse_labels (D F : ℕ → E →L[ℝ] E) (X : Fin N → E →L[ℝ] E)
    (Γ : ℝ) (x : E) (k l : ℕ) :
    r102IndexedHeatWord F (fun _ => Γ • ∑ i,X i) l
      (r102IndexedHeatWord D (fun _ => Γ • ∑ i,X i) k x) =
      Γ^(k+l) • ∑ w : (Fin k → Fin N) × (Fin l → Fin N),
        r102IndexedHeatWord F (r102TraceLabelInsertions X w.2) l
          (r102IndexedHeatWord D (r102TraceLabelInsertions X w.1) k x) := by
  rw [labels_sum D, map_smul,map_sum, Fintype.sum_prod_type,pow_add,mul_smul,Finset.smul_sum]
  simp only [labels_sum F]
  simp only [Finset.smul_sum]

theorem cube_coefficient {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (Γ β : ℝ) (p : ℕ×ℕ) (q : I)
    (d : Fin (p.1+1) → ℝ) (e : Fin (p.2+1) → ℝ) :
    let B := Γ • ∑ i,X i
    r102CubeTraceIntegrand hΩ a b₀ b₁ H₀ H₁ X Γ β p q d e =
    ⟪a q,gapWord (r102SpinBathSlabHeat hΩ b₁ H₁) B
      (gapWord (r102SpinBathSlabHeat hΩ b₀ H₀) B (a q) p.1 d) p.2 e⟫_ℝ /
      r102FreeBathPartition Ω β := by
  intro B
  unfold B r102CubeTraceIntegrand
  rw [gap_to_indexed,gap_to_indexed,collapse_labels,real_inner_smul_right,inner_sum,
    ← Finset.sum_div,mul_div_assoc]
end SK.Slab18
end

noncomputable section
open Micro Set Filter MeasureTheory
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology
namespace SK.Slab18
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem order_linear (D : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E)
    (hd : ∀ v, Continuous (fun t => D t v))
    (hl : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖ ≤ K)
    (n : ℕ) (t : ℝ) (x y : E) (r : ℝ) :
    dysonWord D B (x+y) n t = dysonWord D B x n t + dysonWord D B y n t ∧
    dysonWord D B (r • x) n t = r • dysonWord D B x n t := by
  induction n generalizing t with
  | zero => exact ⟨map_add (D t) _ _,map_smul (D t) _ _⟩
  | succ n ih =>
    have ci (z : E) : IntervalIntegrable
        (fun s => D (t-s) (B (dysonWord D B z n s))) volume 0 t := by
      rw [←volterraIterate_bare]
      exact (volterra_integrand_continuous hd hl
        (volterraIterate_continuous hd hl (hd z) n) t).intervalIntegrable _ _
    constructor
    · simp only [dysonWord,fun s => (ih s).1,map_add]
      exact intervalIntegral.integral_add (ci x) (ci y)
    · simp only [dysonWord,fun s => (ih s).2,map_smul,intervalIntegral.integral_smul]

def order_map (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (ha : 0 ≤ A) (lo : ∀ i,-A ≤ d i) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    E →L[ℝ] E :=
  let D := spectralOrbit b d lo
  let h := order_linear D B (spectralOrbit_continuous b d ha lo) (orbit_local b d lo) n t
  let L : E →ₗ[ℝ] E := {
    toFun := fun x => dysonWord D B x n t
    map_add' := fun x y => (h x y 0).1
    map_smul' := fun r x => (h x 0 r).2 }
  L.mkContinuous (Real.exp (A*t)*((‖B‖*t)^n/(n.factorial:ℝ))) (fun x =>
    (dyson_bound b d B ha lo x ht n).trans_eq (by ring))

theorem one_calendar (D : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E)
    (hd : ∀ v, Continuous (fun t => D t v))
    (hl : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖ ≤ K)
    (n : ℕ) (t : ℝ) (x : E) (L : E →L[ℝ] ℝ) :
    gapCalendarIntegral n t (fun d => L (gapWord D B x n d)) = L (dysonWord D B x n t) := by
  rw [←gapCalendarIntegral_eq_dyson hd hl]
  exact (gapCalendarIntegral_mapL n t L (gapWord_continuous hd hl x n)).symm

theorem both_calendars (b b' : HilbertBasis I ℝ E) (d e : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (ha : 0 ≤ A) (lo : ∀ i,-A ≤ d i) (ll : ∀ i,-A ≤ e i)
    (k l : ℕ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : E) (L : E →L[ℝ] ℝ) :
    let D := spectralOrbit b d lo
    let F := spectralOrbit b' e ll
    twoSlabCalendarIntegral k l s t (fun r z =>
      L (gapWord F B (gapWord D B x k r) l z)) =
    L (dysonWord F B (dysonWord D B x k s) l t) := by
  intro D F
  unfold twoSlabCalendarIntegral
  simp_rw [one_calendar F B (spectralOrbit_continuous b' e ha ll) (orbit_local b' e ll)]
  exact one_calendar D B (spectralOrbit_continuous b d ha lo) (orbit_local b d lo)
    k s x (L.comp (order_map b' e B ha ll l ht))

variable {J : Type} [Fintype J] {N : ℕ}

omit [Fintype J] in
theorem flip_section (x : Cube N) (i : Fin N) (u : FiniteBathFock J) :
    r102LabeledSpinFlip i (r102CubeBathSection x u) = r102CubeBathSection (Micro.flip i x) u := by
  have inv : Function.Involutive (Micro.flip i) := by
    intro z
    funext j
    by_cases h : j=i <;> simp [Micro.flip,h]
  apply lp.ext
  funext p
  rw [r102_labeled_spin_flip_at,r102_cube_bath_section_at,r102_cube_bath_section_at]
  by_cases h : p.1 = Micro.flip i x
  · have e : (r102LabeledSpinIndexFlip i p).1 = x := (congrArg (Micro.flip i) h).trans (inv _)
    rw [if_pos e,if_pos h]; rfl
  · have e : (r102LabeledSpinIndexFlip i p).1 ≠ x :=
      fun h' => h ((inv _).symm.trans (congrArg (Micro.flip i) h'))
    rw [if_neg e,if_neg h]

/-- Evaluate the literal indexed word, including its final spin state,
before any exchange of trace and integral. -/
theorem follow_word {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ) (x : Cube N)
    (u : FiniteBathFock J) (d : ℕ → {t : ℝ // 0<t})
    (l : ℕ → Fin N) (k : ℕ) :
    let r := r102FollowLabeledFlips x l
    let X := r102TraceLabelInsertions (r102LabeledSpinFlip (J:=J)) (fun i : Fin k => l i.val)
    r102IndexedHeatWord (fun i => r102OriginalUnperturbedSlabHeat hΩ g site E (d i)) X k
      (r102CubeBathSection x u) =
    r102CubeBathSection (r k) (r102FrozenOscillatorWord hΩ U
      (fun i => r102SiteForce Ω g site (r i)) (fun i => E (r i)) d u k) := by
  intro r X
  have step (i : ℕ) (hi : i<k) : X (i+1) = r102LabeledSpinFlip (l i) := by
    unfold X r102TraceLabelInsertions
    rw [dif_pos (by omega)]; rfl
  suffices h : ∀ j : ℕ, j ≤ k →
      r102IndexedHeatWord (fun i => r102OriginalUnperturbedSlabHeat hΩ g site E (d i)) X j
        (r102CubeBathSection x u) =
      r102CubeBathSection (r j) (r102FrozenOscillatorWord hΩ U
        (fun i => r102SiteForce Ω g site (r i)) (fun i => E (r i)) d u j) from h k le_rfl
  intro j hj
  induction j with
  | zero =>
    exact r102_original_unperturbed_slab_heat_at_sector hΩ (d 0).property U hU g site E x u
  | succ j ih =>
    simp only [r102IndexedHeatWord,ContinuousLinearMap.comp_apply,ih (by omega),step j hj,
      flip_section,r102FrozenOscillatorWord]
    exact r102_original_unperturbed_slab_heat_at_sector hΩ (d (j+1)).property U hU g site E _ _

variable {M : ℕ}

omit [CompleteSpace E] in
/-- Two chronological Dyson sums in a fixed measured coefficient.
The summability input here is instantiated from the whole occupation bound. -/
theorem row_sums (D F : ℝ → E →L[ℝ] E) (B U V : E →L[ℝ] E)
    (s t : ℝ) (x : E) (L : E →L[ℝ] ℝ) (w : ℕ × ℕ → ℝ)
    (sw : Summable w)
    (interp : ∀ k l,w (k,l) = L (dysonWord F B (dysonWord D B x k s) l t))
    (hu : HasSum (fun k => dysonWord D B x k s) (U x))
    (hv : ∀ y,HasSum (fun l => dysonWord F B y l t) (V y)) :
    (∑' p,w p) = L (V (U x)) := by
  rw [sw.tsum_prod]
  refine Eq.trans ?_ ((L.comp V).hasSum hu).tsum_eq
  apply tsum_congr
  intro k
  simp_rw [interp]
  exact (L.hasSum (hv _)).tsum_eq

theorem coefficient_calendar {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} (hC : 0≤C) {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (Γ β : ℝ) (p : ℕ×ℕ) (q : I)
    (s : ℝ) {t : ℝ} (ht : 0≤t) :
    let B := Γ • ∑ i,X i
    let L := (r102FreeBathPartition Ω β)⁻¹ • innerSL ℝ (a q)
    twoSlabCalendarIntegral p.1 p.2 s t (r102CubeTraceIntegrand hΩ a b₀ b₁ H₀ H₁ X Γ β p q) =
    L (dysonWord (r102SpinBathSlabHeat hΩ b₁ H₁) B
      (dysonWord (r102SpinBathSlabHeat hΩ b₀ H₀) B (a q) p.1 s) p.2 t) := by
  intro B L
  refine Eq.trans ?_ (both_calendars b₀ b₁ _ _ B hC
    (r102_walsh_bath_energy_floor hΩ H₀) (r102_walsh_bath_energy_floor hΩ H₁) p.1 p.2 s ht (a q) L)
  apply congrArg (twoSlabCalendarIntegral p.1 p.2 s t)
  funext d e
  rw [cube_coefficient,div_eq_inv_mul]
  rfl

theorem trace_join [Countable I] {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j)
    (a : HilbertBasis I ℝ E) (b₀ b₁ : HilbertBasis (Cube N×(J→ℕ)) ℝ E)
    {C : ℝ} (hC : 0≤C) {off₀ off₁ : Cube N→ℝ} (H₀ : ∀x,-C≤off₀ x) (H₁ : ∀x,-C≤off₁ x)
    (X : Fin N→E→L[ℝ] E) (hX : ∀i,‖X i‖≤1) (Γ : ℝ) {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (U V : E →L[ℝ] E)
    (hu : ∀x,HasSum (fun k => dysonWord (r102SpinBathSlabHeat hΩ b₀ H₀) (Γ • ∑ i,X i) x k s) (U x))
    (hv : ∀x,HasSum (fun l => dysonWord (r102SpinBathSlabHeat hΩ b₁ H₁) (Γ • ∑ i,X i) x l t) (V x)) :
    let W := r102CubeTraceIntegrand hΩ a b₀ b₁ H₀ H₁ X Γ (s+t)
    let z := fun p : ℕ×ℕ => twoSlabCalendarIntegral p.1 p.2 s t (fun d e => ∑' i,W p i d e)
    Summable z ∧
    (∑' i,⟪a i,V (U (a i))⟫_ℝ) = r102FreeBathPartition Ω (s+t) * ∑' p,z p := by
  intro W z
  let v (p : ℕ×ℕ) (i : I) := twoSlabCalendarIntegral p.1 p.2 s t (W p i)
  obtain ⟨abs,coeff,exchange⟩ := r102_cube_two_slab_dyson_trace_exchange hΩ a b₀ b₁ hC H₀ H₁ X
    hX Γ hs ht (actual_cont hΩ a b₀ b₁ hC H₀ H₁ X Γ (s+t))
  have su : Summable (fun pi : (ℕ×ℕ)×I => v pi.1 pi.2) := abs.of_abs
  refine ⟨su.prod.congr coeff,?_⟩
  let Z := r102FreeBathPartition Ω (s+t)
  have hz : 0<Z := r102_free_bath_partition_pos hΩ (add_pos hs ht)
  have h (q : I) : (∑' p,v p q) = Z⁻¹ * ⟪a q,V (U (a q))⟫_ℝ := by
    have sv : Summable (fun p => v p q) :=
      su.comp_injective (i:=fun p => (p,q)) (fun _ _ e => congrArg Prod.fst e)
    exact row_sums _ _ _ U V s t (a q) (Z⁻¹ • innerSL ℝ (a q)) _ sv
      (fun k l => coefficient_calendar hΩ a b₀ b₁ hC H₀ H₁ X Γ (s+t) (k,l) q s ht.le)
      (hu _) hv
  have hx : (∑' i,∑' p,v p i) = ∑' p,z p := exchange
  rw [←hx]
  simp_rw [h]
  rw [tsum_mul_left,mul_inv_cancel_left₀ hz.ne']

variable {n m : ℕ}

omit [CompleteSpace E] in
theorem bound_independent (b : HilbertBasis I ℝ E) (d : I → ℝ)
    {A B : ℝ} (h : ∀ i,-A≤d i) (k : ∀ i,-B≤d i) :
    spectralOrbit b d h = spectralOrbit b d k := by
  funext t
  apply ContinuousLinearMap.ext
  intro x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [spectralOrbit_repr,spectralOrbit_repr]

/-- The normalized scalar integrand of the actual two-slab expansion. -/
def entries (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ)
    (hw : ∀ i,0<w i) (c r : ℝ) :=
  r102CubeTraceIntegrand (rate_pos (n:=n) hw) r102CommonSpinOccupationBasis
    (slabFrame β a w c n) (slabFrame β a w r n)
    (r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw) (drive n β a w c) (drive n β a w r) (energy g) (energy g)).2.1 (r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw) (drive n β a w c) (drive n β a w r) (energy g) (energy g)).2.2
    r102LabeledSpinFlip Γ β

def cell (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ)
    (hw : ∀ i,0<w i) (s c r : ℝ) (p : ℕ×ℕ) :=
  twoSlabCalendarIntegral p.1 p.2 s (β-s)
    (fun d e => ∑' i,entries Γ β g a w hw c r p i d e)

def labeledTrace (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ)
    (hw : ∀ i,0<w i) (s c r : ℝ) :=
  r102FreeBathPartition (rates n w) β * ∑' p,cell Γ β g a w hw s c r p

theorem diagonal_reduce (b : Frame17 n m) (e : Index n m → ℝ) {β s Z : ℝ}
    (h : HasSum (mixedWeight β s b b e e) Z) : (∑' i,Real.exp (-β*e i)) = Z := by
  rw [←h.tsum_eq,h.summable.tsum_prod]
  apply tsum_congr
  intro i
  rw [tsum_eq_single i]
  · simp only [mixedWeight,(orthonormal_iff_ite.mp b.orthonormal) i i,if_true,one_pow,mul_one,
      ←Real.exp_add]
    congr 1
    ring
  · intro j hj
    simp only [mixedWeight,orthonormal_iff_ite.mp b.orthonormal,if_neg (Ne.symm hj),
      zero_pow (by decide : (2:ℕ)≠0),mul_zero]

/-- A single choice of self-adjoint diagonalization per amplitude works
for every interior cut, and for equal or unequal pairs of amplitudes. -/
theorem chronological_traces (hn : 0<n) (Γ β : ℝ) (g : Sample n)
    (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i) :
    ∃ (b : ℝ → Frame17 n m) (e : ℝ → Index n m → ℝ),
      (∀ c,spectral Γ β g a w c (b c) (e c) ∧ IsSelfAdjoint (ham (b c) (e c))) ∧
      ∀ s : ℝ,0<s → s<β → ∀ c r : ℝ,
        Summable (cell Γ β g a w hw s c r) ∧
        (∑' i,Real.exp (-β*e c i)) = labeledTrace Γ β g a w hw s c c ∧
        (∑' j,Real.exp (-β*e r j)) = labeledTrace Γ β g a w hw s r r ∧
        HasSum (mixedWeight β s (b c) (b r) (e c) (e r)) (labeledTrace Γ β g a w hw s c r) := by
  choose b e lo h using fun c => full_heat hn Γ β g a w hw c
  refine ⟨b,e,fun c => ⟨(h c).1,(h c).2.1⟩,?_⟩
  intro s hs ht
  have step (c r : ℝ) :
      Summable (cell Γ β g a w hw s c r) ∧
      HasSum (mixedWeight β s (b c) (b r) (e c) (e r)) (labeledTrace Γ β g a w hw s c r) := by
    have hp := sub_pos.mpr ht
    let Ω := rates n w
    have hΩ : ∀j,0<Ω j := rate_pos hw
    let Z := r102_original_two_slab_offset_bounds (rate_pos (n:=n) hw) (drive n β a w c) (drive n β a w r) (energy g) (energy g)
    let U (x t : ℝ) := spectralOrbit (b x) (e x) (lo x) t
    let R : Frame17 n m := r102CommonSpinOccupationBasis
    have coeff (x : ℝ) {K : ℝ}
        (lower : ∀ y,-K ≤ r102OriginalSlabOffset Ω (drive n β a w x) (energy g) y)
        {t : ℝ} (ht : 0<t) (v : Space n m) :
        HasSum (fun k => dysonWord (r102SpinBathSlabHeat hΩ (slabFrame β a w x n) lower)
          (insert n m Γ) v k t) (U x t v) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,q,_⟩ := h x
      unfold r102SpinBathSlabHeat
      rw [bound_independent (slabFrame β a w x n) _ (r102_walsh_bath_energy_floor hΩ lower) (r102_walsh_bath_energy_floor hΩ (r102_original_slab_offset_floor Ω (drive n β a w x) (energy g)))]
      exact q v t ht.le
    have key := trace_join hΩ R (slabFrame β a w c n) (slabFrame β a w r n)
      Z.1 Z.2.1 Z.2.2 r102LabeledSpinFlip r102_labeled_spin_flip_norm_le Γ hs hp
      (U c s) (U r (β-s)) (coeff c Z.2.1 hs) (coeff r Z.2.2 hp)
    dsimp only at key
    rw [add_sub_cancel] at key
    have eq : (∑' i,⟪R i,U r (β-s) (U c s (R i))⟫_ℝ) = labeledTrace Γ β g a w hw s c r := key.2
    refine ⟨key.1,?_⟩
    rw [←eq]
    exact mixed_hasSum (b c) (b r) R (e c) (e r) (lo c) (lo r) (h c).1.2.1 (h r).1.2.1 hs ht
  exact fun c r => ⟨(step c r).1,diagonal_reduce _ _ (step c c).2,
    diagonal_reduce _ _ (step r r).2,(step c r).2⟩
end SK.Slab18

-- REPORTS
#check SK.Slab18.create_row
#print axioms SK.Slab18.create_row
#check SK.Slab18.zero_flip_row
#print axioms SK.Slab18.zero_flip_row
#check SK.Slab18.actual_sector_row
#print axioms SK.Slab18.actual_sector_row
#check SK.Slab18.rate_pos
#print axioms SK.Slab18.rate_pos
#check SK.Slab18.driven_spectral
#print axioms SK.Slab18.driven_spectral
#check SK.Slab18.native_graph
#print axioms SK.Slab18.native_graph
#check SK.Slab18.dyson_bound
#print axioms SK.Slab18.dyson_bound
#check SK.Slab18.dyson_abs
#print axioms SK.Slab18.dyson_abs
#check SK.Slab18.ordered_sum
#print axioms SK.Slab18.ordered_sum
#check SK.Slab18.full_heat
#print axioms SK.Slab18.full_heat
#check SK.Slab18.partition_pos
#print axioms SK.Slab18.partition_pos
#check SK.Slab18.mixed_hasSum
#print axioms SK.Slab18.mixed_hasSum
#check SK.Slab18.read_cont
#print axioms SK.Slab18.read_cont
#check SK.Slab18.heat_word_cont
#print axioms SK.Slab18.heat_word_cont
#check SK.Slab18.clock_cont
#print axioms SK.Slab18.clock_cont
#check SK.Slab18.actual_cont
#print axioms SK.Slab18.actual_cont
#check SK.Slab18.labelled_prefix
#print axioms SK.Slab18.labelled_prefix
#check SK.Slab18.labelled_snoc
#print axioms SK.Slab18.labelled_snoc
#check SK.Slab18.labels_sum
#print axioms SK.Slab18.labels_sum
#check SK.Slab18.clock_word_prefix
#print axioms SK.Slab18.clock_word_prefix
#check SK.Slab18.gap_to_indexed
#print axioms SK.Slab18.gap_to_indexed
#check SK.Slab18.collapse_labels
#print axioms SK.Slab18.collapse_labels
#check SK.Slab18.cube_coefficient
#print axioms SK.Slab18.cube_coefficient
#check SK.Slab18.order_linear
#print axioms SK.Slab18.order_linear
#check SK.Slab18.one_calendar
#print axioms SK.Slab18.one_calendar
#check SK.Slab18.both_calendars
#print axioms SK.Slab18.both_calendars
#check SK.Slab18.flip_section
#print axioms SK.Slab18.flip_section
#check SK.Slab18.follow_word
#print axioms SK.Slab18.follow_word
#check SK.Slab18.row_sums
#print axioms SK.Slab18.row_sums
#check SK.Slab18.coefficient_calendar
#print axioms SK.Slab18.coefficient_calendar
#check SK.Slab18.trace_join
#print axioms SK.Slab18.trace_join
#check SK.Slab18.bound_independent
#print axioms SK.Slab18.bound_independent
#check SK.Slab18.diagonal_reduce
#print axioms SK.Slab18.diagonal_reduce
#check SK.Slab18.chronological_traces
#print axioms SK.Slab18.chronological_traces
