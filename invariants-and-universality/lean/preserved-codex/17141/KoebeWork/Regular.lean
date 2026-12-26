import KoebeWork.Arcs
import Mathlib.Topology.Order.ProjIcc

/-! Replace the two deleted tails of each arc by radial spokes. The
middle third of the new parametrization follows the trimmed arc. -/

namespace PlanarHost
noncomputable section
open SimpleGraph unitInterval
universe u
variable {V : Type u} {G : SimpleGraph V} {D : Drawing G}

namespace Trimmed
variable (T : Trimmed D)

private def cut : I := ⟨1/3, by constructor <;> norm_num⟩
private theorem cut_pos : 0 < cut := by change (0:ℝ) < 1/3; norm_num
private theorem cut_lt : cut < σ cut := by change (1:ℝ)/3 < 1-1/3; norm_num
private theorem cut_pos' : 0 < cut.val := cut_pos

private def mid (t : I) : I := Set.projIcc 0 1 zero_le_one (3*t.val-1)

private theorem mid_cont : Continuous mid :=
  continuous_projIcc.comp (by fun_prop : Continuous (fun t : I => 3*t.val-1))

private theorem mid_symm (t : I) : mid (σ t) = σ (mid t) := by
  unfold mid
  rw [coe_symm_eq,symm_projIcc]
  congr 1
  ring

private theorem mid_zero : mid cut = 0 := by
  unfold mid
  rw [Set.projIcc_of_le_left zero_le_one (by change (3:ℝ)*(1/3)-1 ≤ 0; norm_num)]
  rfl

private theorem mid_one : mid (σ cut) = 1 := by rw [mid_symm,mid_zero,symm_zero]

private theorem mid_val {t : I} (l : cut ≤ t) (h : cut ≤ σ t) :
    (mid t).val = 3*t.val-1 := by
  change (1:ℝ)/3 ≤ t.val at l
  change (1:ℝ)/3 ≤ 1-t.val at h
  rw [mid, Set.projIcc_of_mem zero_le_one (by constructor <;> linarith)]

private def spoke (d : G.Dart) (t : I) : ℂ :=
  D.p d.fst + ((t.val/cut.val : ℝ) : ℂ) * (T.γ d 0 - D.p d.fst)

private theorem spoke_cont (d : G.Dart) : Continuous (T.spoke d) := by
  unfold spoke
  fun_prop

private theorem spoke_zero (d : G.Dart) : T.spoke d 0 = D.p d.fst := by simp [spoke]

private theorem spoke_end (d : G.Dart) : T.spoke d cut = T.γ d 0 := by
  simp [spoke,div_self cut_pos'.ne']

private theorem spoke_dist (d : G.Dart) (t : I) :
    dist (T.spoke d t) (D.p d.fst) = t.val/cut.val*T.r := by
  have h := T.start d
  rw [dist_eq_norm] at h
  rw [dist_eq_norm,spoke,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg t.property.1 cut_pos'.le), h]

private def extend (d : G.Dart) (t : I) : ℂ :=
  if cut ≤ t then
    if cut ≤ σ t then T.γ d (mid t) else T.spoke d.symm (σ t)
  else T.spoke d t

private theorem extend_cont (d : G.Dart) : Continuous (T.extend d) := by
  have middle : Continuous (fun t : I =>
      if cut ≤ σ t then T.γ d (mid t) else T.spoke d.symm (σ t)) := by
    refine Continuous.if_le ((T.cont d).comp mid_cont)
      ((T.spoke_cont d.symm).comp continuous_symm) continuous_const continuous_symm ?_
    intro t ht
    change cut = σ t at ht
    have ht' : t = σ cut := by rw [ht,symm_symm]
    change T.γ d (mid t) = T.spoke d.symm (σ t)
    rw [ht',mid_one,symm_symm,spoke_end,T.rev,symm_zero]
  refine Continuous.if_le middle (T.spoke_cont d) continuous_const continuous_id ?_
  intro t ht
  change cut = t at ht
  subst t
  rw [ite_eq_left cut_lt.le,mid_zero, spoke_end]

private theorem extend_rev (d : G.Dart) (t : I) : T.extend d.symm t = T.extend d (σ t) := by
  unfold extend
  rw [symm_symm,Dart.symm_symm]
  by_cases h : cut ≤ t
  · by_cases k : cut ≤ σ t
    · simp only [h,k,ite_true,T.rev,mid_symm]
    · simp only [h,k,ite_true,ite_false]
  · have k : cut ≤ σ t := cut_lt.le.trans (strictAnti_symm (lt_of_not_ge h)).le
    simp only [h,k,ite_true,ite_false]

private theorem middle {t : I} (d : G.Dart) (l : cut ≤ t) (h : cut ≤ σ t) :
    T.extend d t = T.γ d (mid t) := by rw [extend,ite_eq_left l,ite_eq_left h]

private theorem left {t : I} (d : G.Dart) (h : t ≤ cut) : T.extend d t = T.spoke d t := by
  rcases h.eq_or_lt with rfl|h'
  · rw [middle _ _ le_rfl cut_lt.le,mid_zero,spoke_end]
  · rw [extend,ite_eq_right h'.not_ge]

private theorem near {t : I} (d : G.Dart) (h : t < cut) :
    dist (T.extend d t) (D.p d.fst) < T.r := by
  rw [T.left d h.le,spoke_dist]
  exact mul_lt_of_lt_one_left T.pos ((div_lt_one cut_pos').mpr h)

private theorem center {v w : V} {z : ℂ} (hv : dist z (D.p v) < T.r)
    (hw : dist z (D.p w) < T.r) : v = w := by
  by_contra h
  linarith [T.apart v w h, dist_triangle_left (D.p v) (D.p w) z]

private theorem classify {d : G.Dart} {t : I} {v : V}
    (h : dist (T.extend d t) (D.p v) < T.r) :
    (v = d.fst ∧ t < cut) ∨ (v = d.snd ∧ σ t < cut) := by
  rcases lt_or_ge t cut with l|l
  · exact Or.inl ⟨T.center h (T.near d l),l⟩
  rcases lt_or_ge (σ t) cut with k|k
  · have h' := T.near d.symm k
    rw [extend_rev,symm_symm] at h'
    exact Or.inr ⟨T.center h h',k⟩
  rw [T.middle _ l k] at h
  exact False.elim (h.not_ge (T.outside _ _ _))

private theorem equal_times {d e : G.Dart} {s t : I} (hs : s < cut) (ht : t < cut)
    (hc : d.fst = e.fst) (h : T.extend d s = T.extend e t) : s = t := by
  have eq := congrArg (fun z => dist z (D.p d.fst)) h
  change dist (T.extend d s) (D.p d.fst) = dist (T.extend e t) (D.p d.fst) at eq
  rw [T.left _ hs.le,T.left _ ht.le,spoke_dist,hc,spoke_dist] at eq
  exact Subtype.ext ((div_left_inj' cut_pos'.ne').mp (mul_right_cancel₀ T.pos.ne' eq))

private theorem inject_left {d : G.Dart} {s t : I} (hs : s < cut)
    (h : T.extend d s = T.extend d t) : s = t := by
  have hu := T.near d hs
  rw [h] at hu
  rcases T.classify hu with ⟨_,ht⟩|⟨e,_⟩
  · exact T.equal_times hs ht rfl h
  · exact False.elim (d.fst_ne_snd e)

private theorem extend_simple (d : G.Dart) : Function.Injective (T.extend d) := by
  intro s t h
  rcases lt_or_ge s cut with hs|hs
  · exact T.inject_left hs h
  rcases lt_or_ge t cut with ht|ht
  · exact (T.inject_left ht h.symm).symm
  have he : T.extend d.symm (σ s) = T.extend d.symm (σ t) := by
    rwa [extend_rev,extend_rev,symm_symm,symm_symm]
  rcases lt_or_ge (σ s) cut with hs'|hs'
  · exact symm_inj.mp (T.inject_left hs' he)
  rcases lt_or_ge (σ t) cut with ht'|ht'
  · exact symm_inj.mp (T.inject_left ht' he.symm).symm
  rw [T.middle _ hs hs',T.middle _ ht ht'] at h
  have heq := congrArg Subtype.val (T.simple _ h)
  rw [mid_val hs hs',mid_val ht ht'] at heq
  exact Subtype.ext (by linarith)

private theorem collision {d e : G.Dart} {s t : I} (hde : d.edge ≠ e.edge)
    (hs : s < cut) (ht : t < cut) (hc : d.fst = e.fst)
    (h : T.extend d s = T.extend e t) : s = 0 := by
  have he := T.equal_times hs ht hc h
  subst t
  rw [T.left _ hs.le,T.left _ hs.le,spoke,spoke,hc,add_right_inj] at h
  by_contra hn
  have nz : ((s.val/cut.val : ℝ) : ℂ) ≠ 0 :=
    fun eq => div_ne_zero (coe_ne_zero.mpr hn) cut_pos'.ne' (Complex.ofReal_eq_zero.mp eq)
  exact T.disjoint d e 0 0 hde (sub_left_inj.mp (mul_left_cancel₀ nz h))

private theorem meets_left {d e : G.Dart} {s t : I} (hde : d.edge ≠ e.edge)
    (hs : s < cut) (h : T.extend d s = T.extend e t) : s = 0 := by
  have hu := T.near d hs
  rw [h] at hu
  rcases T.classify hu with ⟨hc,ht⟩|⟨hc,ht⟩
  · exact T.collision hde hs ht hc h
  · have he : d.edge ≠ e.symm.edge := by rwa [Dart.edge_symm]
    exact T.collision he hs ht hc (by rwa [extend_rev,symm_symm])

private theorem extend_apart (d e : G.Dart) (s t : I) (hde : d.edge ≠ e.edge)
    (h : T.extend d s = T.extend e t) : s = 0 ∨ s = 1 := by
  rcases lt_or_ge s cut with hs|hs
  · exact .inl (T.meets_left hde hs h)
  rcases lt_or_ge (σ s) cut with hs'|hs'
  · have he : d.symm.edge ≠ e.edge := by rwa [Dart.edge_symm]
    exact .inr (symm_eq_zero.mp (T.meets_left he hs' (by rwa [extend_rev,symm_symm])))
  rw [T.middle _ hs hs'] at h
  rcases lt_or_ge t cut with ht|ht
  · have he := T.near e ht
    rw [← h] at he
    exact False.elim (he.not_ge (T.outside _ _ _))
  rcases lt_or_ge (σ t) cut with ht'|ht'
  · have he := T.near e.symm ht'
    rw [extend_rev,symm_symm,← h] at he
    exact False.elim (he.not_ge (T.outside _ _ _))
  rw [T.middle _ ht ht'] at h
  exact False.elim (T.disjoint _ _ _ _ hde h)

private theorem extend_start (d : G.Dart) : T.extend d 0 = D.p d.fst := by
  rw [T.left _ cut_pos.le,spoke_zero]

private theorem extend_finish (d : G.Dart) : T.extend d 1 = D.p d.snd := by
  rw [← symm_zero,← T.extend_rev,extend_start]
  rfl

private theorem extend_avoid (d : G.Dart) (v : V) (t : I) (h : T.extend d t = D.p v) :
    t = 0 ∨ t = 1 := by
  have hp : dist (T.extend d t) (D.p v) < T.r := by rw [h,dist_self]; exact T.pos
  rcases T.classify hp with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl (T.extend_simple d (h.trans (T.extend_start d).symm))
  · exact .inr (T.extend_simple d (h.trans (T.extend_finish d).symm))

/-- Radial attachments preserve all vertex positions. -/
def attach : Regular G where
  p := D.p
  inj := D.inj
  γ := T.extend
  cont := T.extend_cont
  simple := T.extend_simple
  start := T.extend_start
  finish := T.extend_finish
  rev := T.extend_rev
  avoid := T.extend_avoid
  apart := T.extend_apart
  r := T.r
  pos := T.pos
  ρ := cut
  lt := cut_lt
  gt := cut_pos
  ray := by
    intro d t h
    rw [T.left d h,T.left d le_rfl,spoke_end]
    rfl
  radius := by
    intro d
    rw [T.left d le_rfl,spoke_end,T.start]
  outside := by
    intro d t v ht hu
    have h : cut ≤ σ t := by simpa using strictAnti_symm.antitone hu
    rw [T.middle _ ht h]
    exact T.outside _ _ _
  apartV := T.apart

theorem attach_vertices : T.attach.p = D.p := rfl

end Trimmed

theorem Drawing.regular_same [Finite V] (D : Drawing G) : ∃ J : Regular G, J.p = D.p := by
  obtain ⟨T⟩ := D.trim
  exact ⟨T.attach,T.attach_vertices⟩

theorem Drawing.regular [Finite V] (D : Drawing G) : Nonempty (Regular G) :=
  ⟨D.regular_same.choose⟩

end
end PlanarHost
