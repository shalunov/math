module
public import OrbitCompactHostExact
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

@[expose] public section
open Set Function
open scoped Topology Classical
universe u v w
namespace IU.CompactDynamics
noncomputable section

abbrev CantorAlphabet := ℕ → Bool

theorem Factors.trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : C(X,X)} {V : C(Y,Y)} {T : C(Z,Z)} (h : Factors U V) (k : Factors V T) : Factors U T := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := k
  refine ⟨q.comp p,hq.comp hp,?_⟩
  intro x
  change q (p (U x)) = T (q (p x))
  rw [hp',hq']

theorem compact_map_cantor_factor {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] (U : C(Y,Y)) :
    ∃ V : C(CantorAlphabet,CantorAlphabet), Factors V U := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨q,hqc,hqs⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let H := cantorSpaceHomeomorphNatToCantorSpace
  let A : Set CantorAlphabet := {c | ∀ n : ℕ, q (H c (n+1)) = U (q (H c n))}
  have hc (n : ℕ) : Continuous fun c : CantorAlphabet => q (H c n) :=
    hqc.comp ((continuous_apply n).comp H.continuous)
  have hA : IsClosed A := by
    have he : A = ⋂ n : ℕ, {c | q (H c (n+1)) = U (q (H c n))} := by
      ext c
      simp [A]
    rw [he]
    exact isClosed_iInter fun n => isClosed_eq (hc (n+1)) (U.continuous.comp (hc n))
  have hop (y : Y) : ∃ c : A, q (H c.val 0) = y := by
    choose a ha using fun n : ℕ => hqs ((U^[n]) y)
    refine ⟨⟨H.symm a,?_⟩,?_⟩
    · intro n
      rw [H.apply_symm_apply,ha,ha,Function.iterate_succ_apply']
    · change q (H (H.symm a) 0) = y
      simpa only [H.apply_symm_apply,Function.iterate_zero,id_eq] using ha 0
  let k (c : A) : CantorAlphabet := H.symm (fun n => H c.val (n+1))
  have hk (c : A) : k c ∈ A := by
    intro n
    change q (H (H.symm _) (n+1)) = U (q (H (H.symm _) n))
    rw [H.apply_symm_apply]
    exact c.property (n+1)
  let W : C(A,A) := ⟨fun c => ⟨k c,hk c⟩,
    (H.symm.continuous.comp (continuous_pi fun n =>
      (continuous_apply (n+1)).comp (H.continuous.comp continuous_subtype_val))).subtype_mk hk⟩
  let p : C(A,Y) := ⟨fun c => q (H c.val 0),(hc 0).comp continuous_subtype_val⟩
  have hp : Factors W U := by
    refine ⟨p,hop,?_⟩
    intro c
    change q (H (H.symm _) 0) = U (q (H c.val 0))
    rw [H.apply_symm_apply]
    exact c.property 0
  obtain ⟨c,hc'⟩ := hop (Classical.arbitrary Y)
  let _ : MetricSpace CantorAlphabet := PiNat.metricSpace
  obtain ⟨r,hr,hrange,hlip⟩ := PiNat.exists_lipschitz_retraction_of_isClosed hA ⟨c.val,c.property⟩
  have hrv (b : CantorAlphabet) : r b ∈ A := hrange ▸ Set.mem_range_self b
  let r' : C(CantorAlphabet,A) := ⟨fun b => ⟨r b,hrv b⟩,hlip.continuous.subtype_mk hrv⟩
  have hretract (b : A) : r' b.val = b := Subtype.ext (hr b.val b.property)
  let V : C(CantorAlphabet,CantorAlphabet) :=
    ⟨fun b => (W (r' b)).val,continuous_subtype_val.comp (W.continuous.comp r'.continuous)⟩
  have hV : Factors V W := by
    refine ⟨r',fun b => ⟨b.val,hretract b⟩,?_⟩
    intro b
    exact hretract (W (r' b))
  exact ⟨V,hV.trans hp⟩

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

def CommonCantorHost (F : Set C(K,K)) : Prop :=
  ∃ V : C(CantorAlphabet,CantorAlphabet), ∀ T ∈ F, Factors V T

omit [Nonempty K] in
theorem commonCantorHost_orbitSeparable (F : Set C(K,K)) (h : CommonCantorHost F) :
    OrbitSeparable F := by
  obtain ⟨V,hV⟩ := h
  let _ : MetricSpace CantorAlphabet := PiNat.metricSpace
  exact compactFactors_give_orbitSeparable V F hV

omit [CompactSpace K] in
theorem commonCompactHost_commonCantorHost (F : Set C(K,K)) (h : CommonCompactHost F) :
    CommonCantorHost F := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · exact ⟨ContinuousMap.id _,by simp [hF]⟩
  obtain ⟨Y,t,c,m,U,hU⟩ := h
  let _ : TopologicalSpace Y := t
  let _ : CompactSpace Y := c
  let _ : TopologicalSpace.MetrizableSpace Y := m
  obtain ⟨T,hT⟩ := hF
  obtain ⟨p,hp,_⟩ := hU T hT
  obtain ⟨y,_⟩ := hp (Classical.arbitrary K)
  let _ : Nonempty Y := ⟨y⟩
  obtain ⟨V,hV⟩ := compact_map_cantor_factor U
  exact ⟨V,fun S hS => hV.trans (hU S hS)⟩

/-- Theorem 17.12.1 (Darji–Matheron). The actual sup/inf orbit discrepancy is
    identified in orbitDelta_sup_inf_formula. No restrictions on the family F
    and no pointwise choice of factor maps are imposed. -/
theorem darji_matheron_common_extensions (F : Set C(K,K)) :
    (CommonCantorHost F ↔ CommonCompactHost F) ∧
    (CommonCompactHost F ↔ OrbitSeparable F) ∧
    (CommonCantorHost F ↔ OrbitSeparable F) := by
  have h₁ : CommonCantorHost F → OrbitSeparable F := commonCantorHost_orbitSeparable F
  have h₂ := orbitSeparable_commonCompactHost F
  have h₃ := commonCompactHost_commonCantorHost F
  exact ⟨⟨h₂ ∘ h₁,h₃⟩,⟨commonCompactHost_orbitSeparable F,h₂⟩,⟨h₁,h₃ ∘ h₂⟩⟩

/-- Exact statement with the ordinary metric separability predicate for the
    literal supremum–infimum orbit-profile distance. -/
theorem darji_matheron_metric_common_extensions (F : Set C(K,K)) :
    (CommonCantorHost F ↔ CommonCompactHost F) ∧
    (CommonCompactHost F ↔ TopologicalSpace.SeparableSpace (OrbitMetricFamily F)) ∧
    (CommonCantorHost F ↔ TopologicalSpace.SeparableSpace (OrbitMetricFamily F)) := by
  simpa only [← orbitSeparable_iff_metric_separable] using darji_matheron_common_extensions F

#print axioms darji_matheron_metric_common_extensions
#print axioms darji_matheron_common_extensions
#print axioms compact_map_cantor_factor
end
end IU.CompactDynamics
