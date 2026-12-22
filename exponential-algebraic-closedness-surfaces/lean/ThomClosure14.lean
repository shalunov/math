module
public import ThomSurface14
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {I : Type} {n : ℕ}

def compatible (a b : ℝ) := 0 ≤ a*b

theorem compatible_iff {a b} : compatible a b ↔ (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) :=
  mul_nonneg_iff
theorem compatible_of_label {a b} (h : sgn3 a = sgn3 b) : compatible a b := by
  rw [compatible_iff]
  unfold sgn3 at h
  split_ifs at h <;> grind

/-- Weak Thom lemma: even if some sign tests collapse to zero in a limit,
there cannot be two distinct limit roots with compatible signs. -/
theorem weak_between (d : ℕ) {p : ℝ[X]} (hd : p.natDegree ≤ d) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ k ≤ d, compatible ((derivative^[k] p).eval a) ((derivative^[k] p).eval b)) :
    ∀ t ∈ Icc a b, p.eval t ∈ Icc (min (p.eval a) (p.eval b)) (max (p.eval a) (p.eval b)) := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)]
    simp
  | succ d ih =>
    have hdp : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
    have hds (k : ℕ) (hk : k ≤ d) : compatible ((derivative^[k] p.derivative).eval a)
        ((derivative^[k] p.derivative).eval b) := by
      simpa only [Function.iterate_succ_apply] using hs (k+1) (by omega)
    have H := ih hdp hds
    have hc := p.continuous.continuousOn (s := Icc a b)
    have hf : DifferentiableOn ℝ p.eval (interior (Icc a b)) :=
      fun t _ => (p.hasDerivAt t).differentiableAt.differentiableWithinAt
    have hdab : compatible (p.derivative.eval a) (p.derivative.eval b) := hs 1 (by omega)
    rcases compatible_iff.mp hdab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have hm : MonotoneOn p.eval (Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hf
        intro t ht
        rw [(p.hasDerivAt t).deriv]
        exact (le_min h₁ h₂).trans (H t (interior_subset ht)).1
      intro t ht
      exact ⟨(min_le_left ..).trans (hm (left_mem_Icc.mpr hab) ht ht.1),
        (hm ht (right_mem_Icc.mpr hab) ht.2).trans (le_max_right ..)⟩
    have hm : AntitoneOn p.eval (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hf
      intro t ht
      rw [(p.hasDerivAt t).deriv]
      exact (H t (interior_subset ht)).2.trans (max_le h₁ h₂)
    intro t ht
    exact ⟨(min_le_right ..).trans (hm ht (right_mem_Icc.mpr hab) ht.2),
      (hm (left_mem_Icc.mpr hab) ht ht.1).trans (le_max_left ..)⟩

theorem weak_unique {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ d) {a b : ℝ}
    (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hs : ∀ k ≤ d, compatible ((derivative^[k] p).eval a) ((derivative^[k] p).eval b)) : a = b := by
  have no {a b : ℝ} (h : a < b) (ha : p.eval a = 0) (hb : p.eval b = 0)
      (H : ∀ k ≤ d, compatible ((derivative^[k] p).eval a) ((derivative^[k] p).eval b)) : False := by
    refine Ioo_infinite h ((finite_setOfPred_isRoot hp).subset (show Ioo a b ⊆ {t | p.IsRoot t} from ?_))
    intro t ht
    simpa [ha,hb,IsRoot] using weak_between d hd h.le H t (Ioo_subset_Icc_self ht)
  rcases lt_trichotomy a b with h|h|h
  · exact (no h ha hb hs).elim
  · exact h
  exact (no h hb ha (fun k hk => by simpa [compatible,mul_comm] using hs k hk)).elim

def jetVal (q : Equation I n) (k : ℕ) (x : I → ℝ) (w : Space n × ℝ) :=
  (sp (derivative^[k] q) x w.1).eval w.2

theorem jetVal_eq (q : Equation I n) (k : ℕ) (x : I → ℝ) (w : Space n × ℝ) :
    jetVal q k x w = (derivative^[k] (sp q x w.1)).eval w.2 := by
  simp [jetVal,sp]

theorem jetVal_cont (q : Equation I n) (k : ℕ) (x : I → ℝ) : Continuous (jetVal q k x) := by
  let p := derivative^[k] q
  have h : Continuous (fun z : Space (n+1) => val p (x,z)) :=
    continuous_iff_continuousAt.mpr (fun z => (val_analytic p x z).continuousAt)
  exact h.comp (Continuous.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_snd continuous_fst)

/-- Any bounded selection of a fixed Thom descriptor is continuous on its
own domain, even if the domain is not open or closed or has a cusp. The
nonzero specialization is required only at its points. -/
theorem thom_continuous (q : Equation I n) (x : I → ℝ) (D : Set (Space n)) (g : Space n → ℝ)
    (tag : Fin (q.natDegree+1) → Fin 3)
    (hb : ∀ v ∈ D, |g v| ≤ 1)
    (hn : ∀ v ∈ D, sp q x v ≠ 0)
    (hr : ∀ v ∈ D, (sp q x v).eval (g v) = 0)
    (ht : ∀ v ∈ D, ∀ k : Fin (q.natDegree+1), sgn3 (jetVal q k x (v,g v)) = tag k) :
    ContinuousOn g D := by
  intro a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K := Icc (-1:ℝ) 1 ∩ (Metric.ball (g a) ε)ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl
  let C : Set (Space n × ℝ) := {w | jetVal q 0 x w = 0 ∧
    ∀ k : Fin (q.natDegree+1), compatible (jetVal q k x w) (jetVal q k x (a,g a))}
  have closed_k (k : Fin (q.natDegree+1)) : IsClosed
      {w : Space n × ℝ | compatible (jetVal q k x w) (jetVal q k x (a,g a))} :=
    isClosed_le continuous_const ((jetVal_cont q k x).mul continuous_const)
  have heq : C = {w | jetVal q 0 x w = 0} ∩ ⋂ k : Fin (q.natDegree+1),
      {w | compatible (jetVal q k x w) (jetVal q k x (a,g a))} := by
    ext w; simp [C]
  have hc : IsClosed C := heq ▸ (isClosed_eq (jetVal_cont q 0 x) continuous_const).inter
    (isClosed_iInter closed_k)
  have on (v) (hv : v ∈ D) : (v,g v) ∈ C :=
    ⟨hr v hv,fun k => compatible_of_label ((ht v hv k).trans (ht a ha k).symm)⟩
  have H : ∀ᶠ v in 𝓝 a, ∀ y ∈ K, (v,y) ∉ C := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    apply hc.isOpen_compl.mem_nhds
    intro hC
    obtain ⟨h0,hh⟩ := hC
    have eq : y = g a := by
      apply weak_unique (d := q.natDegree) (hn a ha) natDegree_map_le h0 (hr a ha)
      intro k hk
      simpa only [jetVal_eq] using hh ⟨k,by omega⟩
    exact hy.2 (eq ▸ Metric.mem_ball_self hε)
  obtain ⟨δ,hδ,hH⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨δ,hδ,fun v hv hav => ?_⟩
  by_contra h
  exact hH hav (g v) ⟨abs_le.mp (hb v hv),h⟩ (on v hv)

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
