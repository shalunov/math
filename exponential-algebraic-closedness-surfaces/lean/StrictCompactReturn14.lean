module
public import StrictEtaleConsumer14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n : ℕ} {V : Set (Point n)} {R : Point n → Prop}

/-- Upper complex-support convergence only. Sequences of moving parameters are
allowed. No flatness, reducedness, or convergence of parameter derivatives is
assumed; lower support/central witnesses are supplied separately. -/
def UpperSupport {E T : Type} [TopologicalSpace E] (K : ℕ→Set T) (c : ℕ→T→E) (S : Set E) :=
  ∀ (j : ℕ→ℕ), Tendsto j atTop atTop → ∀ (w : ℕ→T), (∀ k,w k ∈ K (j k)) →
    ∀ v, Tendsto (fun k=>c (j k) (w k)) atTop (𝓝 v) → v∈S

/-- Compactness turns an exact no-zero assertion on the limiting boundary
support into the strict, uniform positive separation required for Window.edge. -/
theorem eventual_edge {E T : Type} [PseudoMetricSpace E] (K : ℕ→Set T) (c : ℕ→T→E)
    (box S : Set E) (compact : IsCompact box) (contained : ∀j x,x∈K j→c j x∈box)
    (upper : UpperSupport K c S) (res : E→Vec n) (ct : ContinuousOn res box)
    (nozero : ∀v∈box,v∈S→ res v ≠ 0) :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀j≥N,∀x∈K j, ε≤‖res (c j x)‖ := by
  by_contra! bad
  let δ (k : ℕ) := 1/((k:ℝ)+1)
  have pos (k : ℕ) : 0<δ k := by dsimp [δ]; positivity
  choose j hj w hw low using fun k : ℕ => bad (δ k) (pos k) k
  let v k := c (j k) (w k)
  have mem (k) : v k∈box := contained _ _ (hw k)
  obtain ⟨a,ha,l,mono,lim⟩ := compact.tendsto_subseq mem
  have lj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hsup := upper (j ∘ l) (lj.comp mono.tendsto_atTop) (w ∘ l) (fun i=>hw (l i)) a lim
  apply nozero a ha hsup
  apply norm_eq_zero.mp
  have lim' := ct a ha |>.tendsto |>.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall fun i=>mem (l i)⟩)
  have zero : Tendsto (fun k=>‖res (v k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) (fun i=>(low i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhds_unique lim'.norm (zero.comp mono.tendsto_atTop)

/-- Assemble an actual Window on V from a compact returning family. Only
limiting boundary zeros are excluded. No scheme multiplicities, finite
analytic morphism, or proper open mapping theorem is needed for this step. -/
theorem window_of_compact_return {E : Type} [PseudoMetricSpace E]
    (K : ℕ→Set (Point n)) (v : ℕ→Point n) (coord : ℕ→Point n→E) (box edge : Set E)
    (D : ℕ→Point n→Vec n) (res : E→Vec n)
    (compact : IsCompact box) (ct : ContinuousOn res box)
    (hK : ∀j,IsCompact (K j)) (sub : ∀j,K j⊆V) (center : ∀j,v j∈K j)
    (good : ∀j,∀p∈K j,R p) (graphR : ∀j,∀p∈K j,D j p=0 ↔ p=graph p.1)
    (localCont : ∀j,ContinuousOn (D j) (K j))
    (hol : ∀j,∀p∈K j,∀ᶠ z in 𝓝 p,DifferentiableAt ℂ (D j) z)
    (inBox : ∀j,∀q∈K j,coord j q ∈ box)
    (upper : UpperSupport (fun j=>{q | q∈K j ∧ K j∉𝓝[V] q}) coord edge)
    (excluded : ∀z∈box,z∈edge→ res z≠0)
    (target : Tendsto (fun j=>res (coord j (v j))) atTop (𝓝 0))
    (approx : ∀ ε:ℝ,0<ε → ∀ᶠ j in atTop,∀q∈K j, ‖D j q-res (coord j q)‖<ε) :
    Nonempty (Window V R) := by
  obtain ⟨ε,ep,N,low⟩ := eventual_edge _ coord box edge compact (fun j q h=>inBox j q h.1) upper res ct excluded
  let j (k : ℕ) := k+N
  have top : Tendsto j atTop atTop := tendsto_atTop_mono (fun k=>Nat.le_add_right k N) tendsto_id
  refine ⟨{
    K := K ∘ j
    v := v ∘ j
    D := D ∘ j
    Z := fun k p=>res (coord (j k) p)
    radius := ε
    pos := ep
    compact := fun k=>hK _
    sub := fun k=>sub _
    test := fun k=>center _
    good := fun k=>good _
    graph_eq := fun k=>graphR _
    continuous := fun k=>localCont _
    hol := fun k=>hol _
    edge := fun k p hp out=>low (j k) (Nat.le_add_left ..) p ⟨hp,out⟩
    centre := target.comp top
    approx := fun e he=>top.eventually (approx e he) }⟩

end EAC.ResultI.Return14
end
