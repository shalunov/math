module
public import RolleLeaves14
@[expose] public section
noncomputable section
open Set Filter Function Polynomial Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

def sgn (t : ℝ) : ℤ := if t<0 then -1 else if 0<t then 1 else 0

theorem local_sign {f : ℝ→ℝ} (h : Continuous f) {x : ℝ} (e : f x≠0) :
    ∀ᶠ y in 𝓝 x,sgn (f y)=sgn (f x) := by
  rcases e.lt_or_gt with lt|gt
  · filter_upwards [h.continuousAt.eventually_lt continuousAt_const lt] with y hy
    simp [sgn,lt,hy]
  filter_upwards [continuousAt_const.eventually_lt h.continuousAt gt] with y hy
  simp [sgn,gt,gt.not_gt,hy,hy.not_gt]

theorem signs_size {I : Type} [Fintype I] (f : I→ℝ→ℝ) (hc : ∀i, Continuous (f i))
    (K : ℕ) (hi : ∀i,(∃t,f i t≠0) → Size (fun t => f i t=0) K)
    (accept : (I→ℤ)→Prop) (he : interior {t | accept (fun i => sgn (f i t))}=∅) :
    Size (fun t => accept (fun i => sgn (f i t))) (Fintype.card I*K) := by
  classical
  let bad := fun i t => (∃z,f i z≠0) ∧ f i t=0
  apply Size.cover bad
  · intro t ht
    by_contra! hn
    have loc (i : I) : ∀ᶠ y in 𝓝 t,sgn (f i y)=sgn (f i t) := by
      by_cases z : ∃z,f i z≠0
      · exact local_sign (hc i) (fun h => hn i ⟨z,h⟩)
      push Not at z
      simp [z]
    have event := (eventually_all.mpr loc).mono (fun y hy => (funext hy).symm ▸ ht)
    have mem : t∈interior {y | accept (fun i => sgn (f i y))} := mem_interior_iff_mem_nhds.mpr event
    rw [he] at mem;exact mem
  intro i s hs
  by_cases h : s.Nonempty
  · obtain ⟨z,hz⟩ := h
    exact hi i (hs z hz).1 s (fun x hx => (hs x hx).2)
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Full sign logic, not just zero tests, with independent polynomial inputs
and arbitrary coefficients for each atom. No tameness hypothesis. -/
theorem polynomial_sign_cells (n d : ℕ) (e : Fin n→Bool) (p q : Fin n→ℝ[X])
    (hp : ∀i,(p i).natDegree≤d) (hq : ∀i,(q i).natDegree≤d) (accept : (Fin n→ℤ)→Prop)
    (he : interior {t | accept fun i => sgn ((q i).eval t - value (e i) ((p i).eval t))}=∅) :
    Size (fun t => accept fun i => sgn ((q i).eval t - value (e i) ((p i).eval t))) (n*(3*d+1)) := by
  let f := fun i t => (q i).eval t-value (e i) ((p i).eval t)
  have hc i : Continuous (f i) := by
    have hv : Continuous (value (e i)) := by cases e i <;> first | exact Real.continuous_arctan | exact Real.continuous_exp
    exact (q i).continuous.sub (hv.comp (p i).continuous)
  have hb i (ne : ∃t,f i t≠0) : Size (fun t => f i t=0) (3*d+1) := by
    obtain ⟨t,ht⟩ := ne
    have hh := polynomial_crossings (e i) d (p i) (q i) (hp i) (hq i) ⟨t,fun h => ht (sub_eq_zero.mpr h)⟩
    intro s hs
    exact (hh s (fun t ht => sub_eq_zero.mp (hs t ht))).trans (by split <;> omega)
  simpa only [Fintype.card_fin] using signs_size f hc (3*d+1) hb accept he
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
