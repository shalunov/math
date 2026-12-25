module
public import IU1183PowerCoordinates
@[expose] public section
open Set Function Filter Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe v u
set_option maxHeartbeats 1000000
variable {D : Type v} [MetricSpace D] {Y : Type u} [TopologicalSpace Y]

/-- Extend the two endpoint prescriptions over the region between them. -/
theorem Power.interpolate (hY : MetricExtensor.{v,u} Y) (t : D → ℝ) (ht : Continuous t)
    {f k : D → Y} (hf : Continuous f) (hk : Continuous k) :
    ∃ g : D → Y, Continuous g ∧ (∀ x, t x ≤ 1 → g x = f x) ∧
      ∀ x, 2 ≤ t x → g x = k x := by
  classical
  let A := {x | t x ≤ 1}
  let B := {x | 2 ≤ t x}
  have hA : IsClosed A := isClosed_le ht continuous_const
  have hB : IsClosed B := isClosed_le continuous_const ht
  let F := A.piecewise f k
  have eA : EqOn F f A := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have eB : EqOn F k B := by
    intro x hx
    have hn : x ∉ A := not_le.mpr ((show (1:ℝ) < 2 by norm_num).trans_le hx)
    exact piecewise_eq_of_notMem _ _ _ hn
  have c := (hf.continuousOn.congr eA).union_of_isClosed (hk.continuousOn.congr eB) hA hB
  obtain ⟨g,hg,he⟩ := hY (hA.union hB) _ (continuousOn_iff_continuous_domRestrict.mp c)
  exact ⟨g,hg,fun x hx => (he ⟨x,Or.inl hx⟩).trans (eA hx),
    fun x hx => (he ⟨x,Or.inr hx⟩).trans (eB hx)⟩

variable [MetrizableSpace Y]
local instance power_metrizable : MetrizableSpace (ℕ → Y) := by
  let := metrizableSpaceMetric Y
  infer_instance
open Power

/-- Countable-power approximation for an arbitrary neighborhood of the diagonal.
Repeated odd coordinates give local continuous decoding of the closed embedding.
Even coordinates are eventually equal to the selected marker. -/
theorem power_embedding_rel (hY : MetricExtensor.{v,u} Y) (b : Y) (f e : D → ℕ → Y)
    (hf : Continuous f) (he : IsClosedEmbedding e) (R : Set ((ℕ → Y) × (ℕ → Y)))
    (hr : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ g : D → ℕ → Y, IsClosedEmbedding g ∧ (∀ x, (f x,g x) ∈ R) ∧
      ∀ x, ∀ᶠ n in atTop, g x (2*n) = b := by
  classical
  let := metrizableSpaceMetric (ℕ → Y)
  obtain ⟨U,ho,hc,hu⟩ := prefix_cover R hr
  obtain ⟨t,ht,hex,good,tail⟩ := thresholds ho hc
  let k (n : ℕ) (x : D) := if n % 2 = 0 then b else e x (Nat.unpair (n/2)).2
  have hk (n : ℕ) : Continuous (k n) := by
    by_cases h : n % 2 = 0
    · simp only [k,ite_eq_left h]
      exact continuous_const
    · simp only [k,ite_eq_right h]
      exact (continuous_apply _).comp he.continuous
  choose g' hg' h1 h2 using fun n => Power.interpolate hY (t n ∘ f) ((ht n).comp hf)
    ((continuous_apply n).comp hf) (hk n)
  let g (x : D) (n : ℕ) := g' n x
  have starts (y : ℕ → Y) : ∃ n, 1 < t n y := by
    obtain ⟨n,hn⟩ := hex y
    exact ⟨n,(show (1:ℝ) < 2 by norm_num).trans hn⟩
  have pre (x : D) (i : ℕ) (hi : i < Nat.find (starts (f x))) : g x i = f x i :=
    h1 i x (le_of_not_gt (Nat.find_min (starts (f x)) hi))
  have close (x : D) : (f x,g x) ∈ R := by
    obtain ⟨i,hi,hm⟩ := good _ _ (Nat.find_spec (starts (f x)))
    exact hu i _ hm (g x) (fun j hj => pre x j (hj.trans_le hi))
  refine ⟨g,of_local_decoder (continuous_pi hg') he ?_,close,?_⟩
  · intro y
    obtain ⟨n,hn⟩ := starts y
    obtain ⟨N,V,hV,hy,_,hv⟩ := cylinder_nhds
      (isOpen_lt (continuous_const (y := (1:ℝ))) (ht n)) hn
    let L := max N n
    have bd (x : D) (hx : g x ∈ V) : Nat.find (starts (f x)) ≤ L := by
      by_cases h : Nat.find (starts (f x)) ≤ N
      · exact h.trans (le_max_left _ _)
      · have h' : 1 < t n (f x) := hv _ hx _ (fun i hi =>
          (pre x i (hi.trans (lt_of_not_ge h))).symm)
        exact (Nat.find_min' (starts (f x)) h').trans (le_max_right _ _)
    let q (z : ℕ → Y) (i : ℕ) := z (2 * Nat.pair L i + 1)
    refine ⟨q,continuous_pi fun i => continuous_apply _,V,hV.mem_nhds hy,?_⟩
    intro x hx
    funext i
    have hl := (bd x hx).trans (Nat.left_le_pair L i)
    have ht' : 2 ≤ (t (2 * Nat.pair L i + 1) ∘ f) x :=
      tail _ _ _ (by omega : 2 * Nat.find (starts (f x)) ≤ 2 * Nat.pair L i + 1)
        (Nat.find_spec (starts (f x)))
    change g' (2 * Nat.pair L i + 1) x = e x i
    rw [h2 _ _ ht']
    simp only [k,ite_eq_right (show (2 * Nat.pair L i + 1) % 2 ≠ 0 by omega),
      show (2 * Nat.pair L i + 1) / 2 = Nat.pair L i by omega,Nat.unpair_pair]
  · intro x
    obtain ⟨n,hn⟩ := starts (f x)
    filter_upwards [eventually_ge_atTop n] with m hm
    have ht' : 2 ≤ (t (2*m) ∘ f) x := tail n _ _ (by omega) hn
    change g' (2*m) x = b
    rw [h2 _ _ ht']
    exact ite_eq_left (by omega)

/-- Approximate a map by a closed embedding with a prescribed even-coordinate
tail, to any strictly positive continuous tolerance on the product. -/
theorem power_close_embedding (hY : MetricExtensor.{v,u} Y) (b : Y) (f e : D → ℕ → Y)
    (hf : Continuous f) (he : IsClosedEmbedding e) (a : (ℕ → Y) → ℝ)
    (ha : Continuous a) (hp : ∀ z, 0 < a z) :
    letI := TopologicalSpace.metrizableSpaceMetric (ℕ → Y)
    ∃ g : D → ℕ → Y, IsClosedEmbedding g ∧ (∀ x, dist (g x) (f x) < a (f x)) ∧
      ∀ x, ∀ᶠ n in atTop, g x (2*n) = b := by
  let := TopologicalSpace.metrizableSpaceMetric (ℕ → Y)
  let R := {z : (ℕ → Y) × (ℕ → Y) | dist z.2 z.1 < a z.1}
  have hR : IsOpen R := isOpen_lt (continuous_snd.dist continuous_fst) (ha.comp continuous_fst)
  exact power_embedding_rel hY b f e hf he R
    (fun y => hR.mem_nhds (show dist y y < a y by rw [dist_self]; exact hp y))

#print axioms Power.interpolate
#print axioms power_embedding_rel
#print axioms power_close_embedding
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
