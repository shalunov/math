import KoebeWork.RegularBase
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous trimming of a finite drawing at small disjoint vertex circles.
The arcs need no piecewise smoothness, finite length or prescribed tangents. -/

namespace PlanarHost
noncomputable section
open SimpleGraph unitInterval Filter Topology
universe u v
variable {V : Type u} {G : SimpleGraph V}

theorem Drawing.pullback (D : Drawing G) {W : Type v} {H : SimpleGraph W}
    (h : Ordinary H G) : Nonempty (Drawing H) := by
  obtain ⟨f,hf⟩ := h
  let lift (d : H.Dart) : G.Dart := ⟨(f d.fst,f d.snd),hf _ _ d.adj⟩
  have inj : Function.Injective lift := by
    intro d e hde
    exact Dart.ext _ _ (Prod.ext (f.injective (congrArg (fun z : G.Dart => z.fst) hde))
      (f.injective (congrArg (fun z : G.Dart => z.snd) hde)))
  refine ⟨⟨D.p ∘ f,D.inj.comp f.injective,D.γ ∘ lift,fun d => D.cont _,
    fun d => D.simple _,fun d => D.start _,fun d => D.finish _,fun d t => D.rev (lift d) t,
    fun d x => D.avoid (lift d) (f x),?_⟩⟩
  intro d e s t hde he
  apply D.apart (lift d) (lift e) s t _ he
  intro h
  apply hde
  rw [dart_edge_eq_iff] at h ⊢
  exact h.imp (fun h => inj h) (fun hh => inj (show lift d = lift e.symm from hh))

namespace Drawing
variable (D : Drawing G)

/-- All second halves stay uniformly away from every vertex except
the terminal vertex. This includes the initial vertex. -/
private def Small (r : ℝ) : Prop :=
  ∀ (d : G.Dart) (v : V), v ≠ d.snd → ∀ t : I, 1/2 ≤ (t : ℝ) →
    r < dist (D.γ d t) (D.p v)

private theorem radius [Finite V] :
    ∃ r : ℝ, 0 < r ∧ (∀ i j, i ≠ j → 2*r < dist (D.p i) (D.p j)) ∧ D.Small r := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*r < dist (D.p i) (D.p j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply eventually_imp_distrib_left.mpr
    intro hij
    have h := dist_pos.mpr (D.inj.ne hij)
    filter_upwards [(eventually_lt_nhds (half_pos h)).filter_mono nhdsWithin_le_nhds] with r hr
    linarith
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, D.Small r := by
    unfold Small
    apply eventually_all.mpr
    intro d
    apply eventually_all.mpr
    intro v
    apply eventually_imp_distrib_left.mpr
    intro hv
    let s := {t : I | 1/2 ≤ (t : ℝ)}
    have hcomp : IsCompact s := (isClosed_le continuous_const continuous_subtype_val).isCompact
    have hn : s.Nonempty := ⟨1,by change (1:ℝ)/2 ≤ 1; norm_num⟩
    obtain ⟨t,ht,hmin⟩ := hcomp.exists_isMinOn hn
      ((D.cont d).dist (continuous_const (y := D.p v))).continuousOn
    have hpos : 0 < dist (D.γ d t) (D.p v) := by
      apply dist_pos.mpr
      intro h
      rcases D.avoid d v t h with rfl|rfl
      · change (1:ℝ)/2 ≤ 0 at ht
        norm_num at ht
      · exact hv (D.inj (h.symm.trans (D.finish d)))
    filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with r hr
    exact fun _ hu => hr.trans_le (hmin hu)
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and (sep.and small)).exists

private theorem lastExit {r : ℝ} (hr : 0 < r) (hs : D.Small r) (d : G.Dart) :
    ∃ t : I, 0 < t ∧ (t : ℝ) < 1/2 ∧ dist (D.γ d t) (D.p d.fst) = r ∧
      ∀ u, t < u → r < dist (D.γ d u) (D.p d.fst) := by
  let f (u : I) := dist (D.γ d u) (D.p d.fst)
  have hc : Continuous f := (D.cont d).dist continuous_const
  have hzero : f 0 = 0 := by simp [f,D.start]
  have hone : r < f 1 := hs d d.fst d.fst_ne_snd 1 (by norm_num)
  have hn : {u : I | f u ≤ r}.Nonempty := ⟨0,hzero.le.trans hr.le⟩
  obtain ⟨t,ht,hm⟩ := (isClosed_le hc continuous_const).isCompact.exists_isGreatest hn
  have hsmall : (t : ℝ) < 1/2 :=
    lt_of_not_ge (fun h => (hs d d.fst d.fst_ne_snd t h).not_ge ht)
  have h1 : t ≤ 1 := t.property.2
  have heq : f t = r := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc h1 hc.continuousOn
      (show r ∈ Set.Icc (f t) (f 1) from ⟨ht,hone.le⟩)
    exact (le_antisymm hu.1 (hm he.le)) ▸ he
  have ht0 : 0 < t := lt_of_le_of_ne (show 0 ≤ t from t.property.1) (by
    rintro rfl
    exact hr.ne (hzero.symm.trans heq))
  exact ⟨t,ht0,hsmall,heq,fun _ hu => lt_of_not_ge (fun h => hu.not_ge (hm h))⟩

/-- Increasing affine reparametrization of a closed subinterval. -/
private def segment (a b t : I) : I :=
  ⟨(1-t.val)*a.val+t.val*b.val, by
    have h := t.property.1
    have k := sub_nonneg.mpr t.property.2
    constructor
    · exact add_nonneg (mul_nonneg k a.property.1) (mul_nonneg h b.property.1)
    · linarith [mul_le_mul_of_nonneg_left a.property.2 k,
        mul_le_mul_of_nonneg_left b.property.2 h]⟩

private theorem segment_cont (a b : I) : Continuous (segment a b) := by
  unfold segment
  fun_prop

private theorem segment_mono {a b : I} (h : a < b) : StrictMono (segment a b) := by
  intro t u htu
  have hp := mul_pos (sub_pos.mpr (show t.val < u.val from htu))
    (sub_pos.mpr (show a.val < b.val from h))
  change (1-t.val)*a.val+t.val*b.val < (1-u.val)*a.val+u.val*b.val
  linarith

private theorem segment_zero (a b : I) : segment a b 0 = a := by
  ext
  simp [segment]

private theorem segment_one (a b : I) : segment a b 1 = b := by
  ext
  simp [segment]

private theorem segment_rev (a b t : I) : segment b (σ a) t = σ (segment a (σ b) (σ t)) := by
  ext
  simp only [segment,coe_symm_eq]
  ring

/-- Last exits from the initial vertex balls occur before half-time.
Using the last exit on the reversed dart for the other cut gives the
first entrance after half-time and preserves the reversal convention. -/
theorem trim [Finite V] : Nonempty (Trimmed D) := by
  obtain ⟨r,hr,hsep,hs⟩ := D.radius
  choose a ha hb hstart hgt using D.lastExit hr hs
  let τ (d : G.Dart) := segment (a d) (σ (a d.symm))
  have lt (d : G.Dart) : a d < σ (a d.symm) := by
    change (a d).val < 1-(a d.symm).val
    linarith [hb d,hb d.symm]
  have mono (d : G.Dart) : StrictMono (τ d) := segment_mono (lt d)
  have start (d : G.Dart) : τ d 0 = a d := segment_zero _ _
  have finish (d : G.Dart) : τ d 1 = σ (a d.symm) := segment_one _ _
  have rev (d : G.Dart) (t : I) : τ d.symm t = σ (τ d (σ t)) := by
    unfold τ
    rw [Dart.symm_symm,segment_rev]
  have rev' (d : G.Dart) (t : I) : D.γ d.symm (τ d.symm t) = D.γ d (τ d (σ t)) := by
    rw [rev,D.rev,symm_symm]
  have st (d : G.Dart) : dist (D.γ d (τ d 0)) (D.p d.fst) = r := by
    rw [start,hstart]
  have en (d : G.Dart) : dist (D.γ d (τ d 1)) (D.p d.snd) = r := by
    have h := st d.symm
    rw [rev',symm_zero] at h
    exact h
  have initial (d : G.Dart) (t : I) (v : V) (h : dist (D.γ d (τ d t)) (D.p v) ≤ r)
      (ht : (τ d t : ℝ) ≤ 1/2) : t = 0 ∧ v = d.fst := by
    have hv : v = d.fst := by
      by_contra hn
      have h' := hs d.symm v hn (σ (τ d t)) ((half_le_symm_iff _).mpr ht)
      rw [D.rev,symm_symm] at h'
      exact h'.not_ge h
    subst v
    refine ⟨?_, rfl⟩
    apply le_antisymm _ (show 0 ≤ t from t.property.1)
    by_contra! hp
    have h' := mono d hp
    rw [start] at h'
    exact (hgt d _ h').not_ge h
  have desc (d : G.Dart) (t : I) (v : V) (h : dist (D.γ d (τ d t)) (D.p v) ≤ r) :
      t = 0 ∧ v = d.fst ∨ t = 1 ∧ v = d.snd := by
    rcases le_total (τ d t : ℝ) (1/2) with ht|ht
    · exact .inl (initial d t v h ht)
    · have h' : dist (D.γ d.symm (τ d.symm (σ t))) (D.p v) ≤ r := by
        rwa [rev',symm_symm]
      have ht' : (τ d.symm (σ t) : ℝ) ≤ 1/2 := by
        rw [rev,symm_symm,coe_symm_eq]
        linarith
      obtain ⟨u,w⟩ := initial d.symm _ v h' ht'
      exact .inr ⟨symm_eq_zero.mp u,w⟩
  refine ⟨⟨r,hr,hsep,fun d => D.γ d ∘ τ d,fun d => (D.cont d).comp (segment_cont _ _),
    fun d => (D.simple d).comp (mono d).injective,rev',st,en,?_,?_,?_⟩⟩
  · intro d t v
    by_contra! h
    rcases desc d t v h.le with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.ne (st d)
    · exact h.ne (en d)
  · intro d t v u w
    by_contra! h
    exact (desc d t v h).elim (fun e => u e.1) (fun e => w e.1)
  · intro d e s t hde h
    rcases D.apart d e _ _ hde h with h|h
    · have hle := (mono d).monotone (show 0 ≤ s from s.property.1)
      rw [start,h] at hle
      exact (ha d).not_ge hle
    · have hle := (mono d).monotone (show s ≤ 1 from s.property.2)
      rw [finish,h] at hle
      exact (show σ (a d.symm) < 1 by simpa using strictAnti_symm (ha d.symm)).not_ge hle

end Drawing
end
end PlanarHost
