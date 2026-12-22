module
public import ExpPolynomial14
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

/-- Analytic, on the entire real line, despite being implemented as a globally
bounded inverse of a periodic meromorphic function. -/
theorem atan_analytic (t : ℝ) : AnalyticAt ℝ Real.arctan t := by
  let f := fun z : ℂ => Complex.log (1+z*Complex.I)
  have eq : Real.arctan=fun t : ℝ => (f t).im := by
    funext x
    simpa [f,Complex.log_im] using (atan_positive (z := 1+(x:ℂ)*Complex.I) (by simp))
  rw [eq]
  apply AnalyticAt.im_ofReal
  exact (analyticAt_clog (z := (1:ℂ)+(t:ℂ)*Complex.I) (by simp [Complex.mem_slitPlane_iff])).comp (f := fun z : ℂ => 1+z*Complex.I) (x := (t:ℂ))
    (show AnalyticAt ℂ (fun z : ℂ => 1+z*Complex.I) (t:ℂ) by fun_prop)

theorem no_interior {f : ℝ→ℝ} (ha : AnalyticOnNhd ℝ f univ) (hn : ∃t,f t≠0) :
    interior {t | f t=0}=∅ := by
  by_contra h
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr h
  have e : f=ᶠ[𝓝 t] 0 := mem_interior_iff_mem_nhds.mp ht
  have eq := ha.eq_of_eventuallyEq analyticOnNhd_const e
  obtain ⟨u,hu⟩ := hn
  exact hu (congrFun eq u)

theorem finite_zero {f : ℝ→ℝ} {d : ℕ} (hi : Size (fun x => f x=0) d) :
    {x | f x=0}.Finite := by
  by_contra hn
  obtain ⟨s,hs,eq⟩ := Set.Infinite.exists_subset_card_eq hn (d+1)
  have := hi s fun _ ht => hs ht
  omega

/-- Rolle on each component away from a finite pole set, counting both the
exceptional endpoints and those roots separated by an exceptional point. -/
theorem pole_rolle {P : ℝ→Prop} {f g : ℝ→ℝ} (E : Finset ℝ)
    (hz : ∀x,x∉E→(P x ↔ f x=0)) (hd : ∀x,x∉E→HasDerivAt f (g x) x)
    {d : ℕ} (hi : Size (fun x => g x=0 ∧ x∉E) d) : Size P (2*E.card+d+1) := by
  classical
  have fin : {x | g x=0 ∧ x∉E}.Finite := by
    by_contra hn
    obtain ⟨s,hs,eq⟩ := Set.Infinite.exists_subset_card_eq hn (d+1)
    have := hi s (fun _ ht => hs ht)
    omega
  let T := fin.toFinset
  have nt : T.card≤d := hi T fun x hx => fin.mem_toFinset.mp hx
  have out : Size (fun x => P x ∧ x∉E) (E.card+d+1) := by
    intro s hs
    apply (Finset.card_le_of_interleaved (t := E∪T) ?_).trans
    · exact Nat.add_le_add_right ((Finset.card_union_le E T).trans (Nat.add_le_add_left nt E.card)) 1
    intro x hx y hy xy _
    by_cases hit : ∃z∈E,z∈Ioo x y
    · obtain ⟨z,hz,mem⟩ := hit;exact ⟨z,Finset.mem_union_left _ hz,mem⟩
    have ok (z : ℝ) (hm : z∈Icc x y) : z∉E := by
      rcases hm.1.eq_or_lt with rfl|xz
      · exact (hs x hx).2
      rcases hm.2.eq_or_lt with rfl|zy
      · exact (hs z hy).2
      exact fun hz => hit ⟨z,hz,xz,zy⟩
    have cont : ContinuousOn f (Icc x y) := fun z hz => (hd z (ok z hz)).continuousAt.continuousWithinAt
    have eq := ((hz x (hs x hx).2).mp (hs x hx).1).trans (((hz y (hs y hy).2).mp (hs y hy).1).symm)
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_zero xy cont eq (fun u hu => hd u (ok u (Ioo_subset_Icc_self hu)))
    exact ⟨z,Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨e,ok z (Ioo_subset_Icc_self hz)⟩),hz⟩
  have ins : Size (fun x => x∈E) E.card := fun s hs => Finset.card_le_card hs
  have H : Size P (E.card+(E.card+d+1)) := ins.combine out (fun x h => by by_cases e : x∈E <;> simp [e,h])
  exact H.mono (by omega)

/-- If the normalized derivative vanishes identically, every unexceptional
root is locally interior, so an empty-interior zero set lies among the poles. -/
theorem pole_constant {P : ℝ→Prop} {f : ℝ→ℝ} (E : Finset ℝ) (he : interior {x|P x}=∅)
    (hz : ∀x,x∉E→(P x ↔ f x=0)) (hd : ∀x,x∉E→HasDerivAt f 0 x) : Size P E.card := by
  intro s hs
  apply Finset.card_le_card
  intro x hx
  by_contra h
  obtain ⟨a,b,hm,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (E.finite_toSet.isClosed.isOpen_compl.mem_nhds (x := x) h)
  have df : DifferentiableOn ℝ f (Ioo a b) := fun t ht => (hd t (sub ht)).differentiableAt.differentiableWithinAt
  have dd : (Ioo a b).EqOn (deriv f) 0 := fun t ht => (hd t (sub ht)).deriv
  have inc : Ioo a b ⊆ {x|P x} := fun t ht => (hz t (sub ht)).mpr <|
    (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo df dd ht hm).trans ((hz x h).mp (hs x hx))
  have err := interior_maximal inc isOpen_Ioo hm
  rw [he] at err;exact err
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
