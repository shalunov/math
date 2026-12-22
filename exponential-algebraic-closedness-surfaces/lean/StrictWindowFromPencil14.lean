module
public import StrictChowCenter14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {n a e m q d : ℕ} {V : Set (Point n)} {R : Point n→Prop}

/-- If a compact chart misses the limiting exceptional support, then no
actual exceptional point remains on it after finitely many scales. -/
theorem eventually_empty_of_disjoint {T E : Type} [PseudoMetricSpace E]
    (K : ℕ→Set T) (c : ℕ→T→E) (B S : Set E) (compact : IsCompact B)
    (bound : ∀j,∀x∈K j,c j x∈B) (upper : UpperSupport K c S) (disj : Disjoint B S) :
    ∀ᶠ j in atTop,K j=∅ := by
  by_contra! h
  have exist (l:ℕ) : ∃j≥l,(K j).Nonempty := by
    obtain ⟨j,hj,ne⟩ := frequently_atTop.mp h l
    exact ⟨j,hj,ne⟩
  choose j ge x mem using exist
  obtain ⟨v,hv,k,mono,lim⟩ := compact.tendsto_subseq fun i=>bound _ _ (mem i)
  have jt : Tendsto j atTop atTop := tendsto_atTop_mono ge tendsto_id
  exact Set.disjoint_left.mp disj hv (upper (j ∘ k) (jt.comp mono.tendsto_atTop) (x ∘ k) (fun i=>mem _) v lim)

/-- A single integrated return criterion, phrased before choosing any
center on the actual variety. The sliced pencil supplies centers, the
separated limiting exceptional support supplies R, and transverse upper
convergence gives all boundary faces. None of these assume an actual zero. -/
theorem window_from_pencil (K : ℕ→Set (Point n)) (c : ℕ→Point n→ProductCoords a e)
    (D : ℕ→Point n→Vec n) (B E : Set (ProductCoords a e)) (hk : ∀j,IsCompact (K j))
    (sub : ∀j,K j⊆V) (test : ∀j,∀x∈K j,D j x=0↔x=graph x.1)
    (cont : ∀j,ContinuousOn (D j) (K j)) (hol : ∀j,∀x∈K j,∀ᶠ z in 𝓝 x,DifferentiableAt ℂ (D j) z)
    (γ : Vec e→Vec a) (ct : Continuous γ) (pack : Vec a × Vec e→L[ℂ] Vec n) (inj : Function.Injective pack)
    (compact : IsCompact B) (core : (0,γ 0,0)∈interior B) (bound : ∀j,∀x∈K j,c j x∈B)
    (inside : ∀j,∀x∈K j,c j x∈interior B→K j∈𝓝[V] x)
    (flat : UpperSupport K c {y | y.2.2=0})
    (exception : UpperSupport (fun j=>{x | x∈K j∧¬R x}) c E) (disj : Disjoint B E)
    (uniform : ∀ε:ℝ,0<ε→∀ᶠ j in atTop,∀x∈K j,‖D j x-transverseDefect γ pack (c j x)‖<ε)
    (Q : ℕ→Set (Point n)) (slice : ∀j,Q j⊆K j) (S : Set (ProductCoords a e)) (up : UpperSupport Q c S)
    (sep : ProductCoords a e→ℂ) (cts : ContinuousOn sep B)
    (separates : ∀y∈B,y∈S→sep y=sep (0,γ 0,0)→y=(0,γ 0,0))
    (P : ℕ→Polynomial ℂ) (M : ℕ) (mon : ∀j,(P j).Monic) (deg : ∀j,(P j).natDegree≤M)
    (vanish : Tendsto (fun j=>(P j).eval (sep (0,γ 0,0))) atTop (𝓝 0))
    (lift : ∀j b,(P j).eval b=0→∃x∈Q j,sep (c j x)=b) : Nonempty (Window V R) := by
  obtain ⟨j,x,jt,mem,lim⟩ := center_from_pencil Q c B S (0,γ 0,0) sep P M compact
    (fun i t ht=>bound _ _ (slice _ ht)) up cts separates mon deg vanish lift
  have empty := eventually_empty_of_disjoint _ c B E compact (fun j x hx=>bound _ _ hx.1) exception disj
  obtain ⟨N,hN⟩ := eventually_atTop.mp (jt.eventually empty)
  let s (i : ℕ) := i+N
  have st : Tendsto s atTop atTop := tendsto_atTop_mono (fun k=>Nat.le_add_right k N) tendsto_id
  let k := j ∘ s
  have kt : Tendsto k atTop atTop := jt.comp st
  let F : Frame V R (ProductCoords a e) := {
    K:=K ∘ k, coord:=c ∘ k, center:=x ∘ s, D:=D ∘ k, compact:=fun i=>hk _, sub:=fun i=>sub _,
    mem:=fun i=>slice _ (mem _), zero:=fun i=>test _, cont:=fun i=>cont _, hol:=fun i=>hol _,
    good:=fun i p hp => by
      by_contra nr
      have h : p∈{p | p∈K (j (s i)) ∧ ¬R p}:=⟨hp,nr⟩
      rw [hN (s i) (Nat.le_add_left ..)] at h
      exact h }
  apply window_of_transverse F B γ ct pack inj compact core (fun i=>bound _) (fun i=>inside _)
  · intro l lt z mem y ly
    exact flat (k ∘ l) (kt.comp lt) z mem y ly
  · exact lim.comp st
  · exact fun ε pos=>kt.eventually (uniform ε pos)

end EAC.ResultI.Return14
end
