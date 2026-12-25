module
public import IU1183Bottom
import all IU1183Localized
@[expose] public section
open Set Function Filter Topology TopologicalSpace Metric
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1600000
variable {Y : Type u} [MetricSpace Y] {X : Type v} [MetricSpace X]

/-- A continuous positive height below an open neighborhood of the
vertex section. Here the radius may vary over both base variables. -/
theorem Bottom.height {E : Type*} [NormedAddCommGroup E]
    (W : Set (X × Y × MetricCone E)) (hw : IsOpen W)
    (hw0 : ∀ x y, (x,y,coneVertex E) ∈ W) :
    ∃ ε : X × Y → ℝ, Continuous ε ∧ (∀ y, 0 < ε y) ∧ (∀ y, ε y ≤ 1) ∧
      ∀ p : X × Y × MetricCone E, p.2.2.val.1 ≤ ε (p.1,p.2.1) → p ∈ W := by
  by_cases he : Wᶜ.Nonempty
  · let c (z : X × Y) := (z.1,z.2,coneVertex E)
    let d (z : X × Y) := infDist (c z) Wᶜ
    have cd : Continuous d := (continuous_infDist_pt Wᶜ).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hd (z : X × Y) : 0 < d z :=
      (hw.isClosed_compl.notMem_iff_infDist_pos he).mp (fun h => h (hw0 _ _))
    refine ⟨fun z => min 1 (d z / 2),continuous_const.min (cd.div_const _),
      fun z => lt_min zero_lt_one (half_pos (hd z)),fun _ => min_le_left _ _,?_⟩
    rintro ⟨x,y,q⟩ hq
    by_contra hc
    have up : d (x,y) ≤ dist (x,y,coneVertex E) (x,y,q) :=
      infDist_le_dist_of_mem (show (x,y,q) ∈ Wᶜ from hc)
    rw [dist_prod_same_left,dist_prod_same_left,dist_comm] at up
    change d (x,y) ≤ dist q.val (0,0) at up
    rw [Cone.vertex_dist] at up
    exact (half_lt_self (hd (x,y))).not_ge (up.trans (hq.trans (min_le_right _ _)))
  exact ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one,fun _ => le_rfl,fun p _ =>
    Classical.byContradiction (fun h => he ⟨p,h⟩)⟩

/-- Uniform source control near the bottom over K. A horizontal
diagonal neighborhood and a continuous variable height are chosen
simultaneously for all centers in X. -/
theorem bottom_control (h : ControlledCollapse.{w} Y) (y₀ : Y)
    (K O : Set X) (hk : IsClosed K) (ho : IsOpen O) (ko : K ⊆ O)
    (R : Set ((X × Y × MetricCone (BoundaryHilbert Y)) ×
      (X × Y × MetricCone (BoundaryHilbert Y)))) (hR : ∀ z, R ∈ 𝓝 (z,z)) :
    let E := BoundaryHilbert Y
    let A := X × Y × MetricCone E
    ∃ (T : A ≃ₜ A) (ε : X × Y → ℝ) (D : Set (X × X)),
      (∀ p, (T p).1 = p.1) ∧ (∀ x, T (x,y₀,coneVertex E) = (x,y₀,coneVertex E)) ∧
      (∀ p, p.1 ∉ O → T p = p) ∧ Continuous ε ∧ (∀ y, 0 < ε y) ∧ (∀ y, ε y ≤ 1) ∧
      (∀ x, D ∈ 𝓝 (x,x)) ∧
      ∀ k : X, ∃ U ∈ 𝓝 k, ∀ p q : A, ∀ s ∈ U, ∀ t ∈ U,
        (s,p.1) ∈ D → (t,q.1) ∈ D → p.1 ∈ K → q.1 ∈ K →
        p.2.2.val.1 ≤ ε (p.1,p.2.1) → q.2.2.val.1 ≤ ε (q.1,q.2.1) →
        (T p,T q) ∈ R ∧ (T p).2.2.val.1 ≤ 1/3 ∧ (T q).2.2.val.1 ≤ 1/3 := by
  let E := BoundaryHilbert Y
  let A := X × Y × MetricCone E
  let z := (y₀,coneVertex E)
  obtain ⟨r,cr,pr,close⟩ := move_radius R hR
  let d (x : X) := r (x,z)
  have cd : Continuous d := cr.comp (continuous_id.prodMk continuous_const)
  have pd (x : X) : 0 < d x := pr _
  let V := {p : A | dist z p.2 < d p.1 / 2 ∧ p.2.2.val.1 < 1/3}
  have hv : IsOpen V :=
    (isOpen_lt (continuous_const.dist continuous_snd) ((cd.comp continuous_fst).div_const _)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd.snd).fst continuous_const)
  have hv0 (x : X) : (x,z) ∈ V := ⟨(dist_self z).trans_lt (half_pos (pd x)),
    show (0:ℝ) < 1/3 by norm_num⟩
  obtain ⟨T,base,fix0,off,small⟩ := bottom h y₀ V hv hv0 K O hk ho ko
  let W := T ⁻¹' V ∪ Prod.fst ⁻¹' Kᶜ
  have hw : IsOpen W := (hv.preimage T.continuous).union (hk.isOpen_compl.preimage continuous_fst)
  have hw0 (x : X) (y : Y) : (x,y,coneVertex E) ∈ W := by
    by_cases hx : x ∈ K
    · exact Or.inl (small x hx y)
    exact Or.inr hx
  obtain ⟨ε,ce,pe,le,inW⟩ := Bottom.height W hw hw0
  let D := {p : X × X | dist p.1 p.2 < d p.1 ∧ d p.2 < 2 * d p.1}
  have op : IsOpen D :=
    (isOpen_lt (continuous_fst.dist continuous_snd) (cd.comp continuous_fst)).inter
      (isOpen_lt (cd.comp continuous_snd) (continuous_const.mul (cd.comp continuous_fst)))
  refine ⟨T,ε,D,base,fix0,off,ce,pe,le,
    fun x => op.mem_nhds ⟨by rw [dist_self]; exact pd x,by linarith [pd x]⟩,fun k => ?_⟩
  let U := ball k (d k) ∩ {s | d s < 2 * d k}
  have hu : U ∈ 𝓝 k := inter_mem (ball_mem_nhds k (pd k))
    ((isOpen_lt cd continuous_const).mem_nhds (show d k < 2*d k by linarith [pd k]))
  have near (p : A) (s : X) (hs : s ∈ U) (hp : (s,p.1) ∈ D) (hK : p.1 ∈ K)
      (hh : p.2.2.val.1 ≤ ε (p.1,p.2.1)) :
      dist (k,z) (T p) < 3 * r (k,z) ∧ (T p).2.2.val.1 ≤ 1/3 := by
    have hv' : T p ∈ V := (inW p hh).resolve_right (fun h => h hK)
    have hl : dist z (T p).2 < d (T p).1 / 2 := hv'.1
    rw [base] at hl
    have a : dist s k < d k := hs.1
    have b : d s < 2 * d k := hs.2
    have c : dist s p.1 < d s := hp.1
    have e : d p.1 < 2 * d s := hp.2
    refine ⟨?_,hv'.2.le⟩
    change max (dist k (T p).1) (dist z (T p).2) < 3 * d k
    rw [base]
    exact max_lt (by linarith [dist_triangle_left k p.1 s,dist_comm k s,dist_comm s p.1])
      (by linarith [pd k])
  refine ⟨U,hu,fun p q s hs t ht hsp htq hpk hqk ep eq => ?_⟩
  obtain ⟨np,lp⟩ := near p s hs hsp hpk ep
  obtain ⟨nq,lq⟩ := near q t ht htq hqk eq
  exact ⟨close _ _ _ np nq,lp,lq⟩

#check bottom_control
#print axioms Bottom.height
#print axioms bottom_control
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
