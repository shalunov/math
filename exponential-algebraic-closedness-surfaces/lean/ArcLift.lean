module
public import Substitution
@[expose] public section
noncomputable section
open Set Metric Topology
namespace EAC.ResultI.Count.HP
variable {J : Type} {n p : ℕ} {R : Space n → Output J → Prop}
    {U : Set (Space p)} {r : Space p → Space n} {u : Space p → Output J}

/-- A regular parametrization need only know the graph of the period
projection in the ordered field language. The label can use log. -/
theorem lift_formula (h : DefinedOn false (vars n) r U)
    {S : Set (Space n)} {g : Space n → Output J} (hg : DefinedOn true (labelVars J) g S)
    (hm : MapsTo r U S) :
    DefinedOn true (inputs n J) (fun x => (r x,g (r x))) U := by
  let V := joint (vars p) (inputs n J)
  have hr : Form true V (fun z => z.1 ∈ U ∧ r z.1 = z.2.1) := by
    apply Form.subst_input h (by simp) (fun z : Space p × PlaneData n J => (z.1,z.2.1))
    rintro _ (⟨v,hv,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact .var (Or.inl ⟨v,hv,rfl⟩)
    · exact .var (Or.inr ⟨_,Or.inl ⟨i,rfl⟩,rfl⟩)
  have ho : Form true V (fun z => z.2.1 ∈ S ∧ g z.2.1 = z.2.2) := by
    apply Form.subst_input hg id (fun z : Space p × PlaneData n J => z.2)
    rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨i,j,rfl⟩,rfl⟩)
    · exact .var (Or.inr ⟨_,Or.inl ⟨i,rfl⟩,rfl⟩)
    · exact .var (Or.inr ⟨_,Or.inr ⟨i,j,rfl⟩,rfl⟩)
  apply (hr.conj ho).congr
  rintro ⟨x,y,z⟩
  change (x ∈ U ∧ r x = y) ∧ y ∈ S ∧ g y = z ↔ x ∈ U ∧ (r x,g (r x)) = (y,z)
  constructor
  · rintro ⟨⟨hx,rfl⟩,_,rfl⟩
    exact ⟨hx,rfl⟩
  rintro ⟨hx,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨⟨hx,rfl⟩,hm hx,rfl⟩

theorem segment_analytic (x y : Space p) : AnalyticOnNhd ℝ (mix x y) univ := by
  intro t _
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const :
    AnalyticAt ℝ (id • fun _ : ℝ => (y-x)) t)

variable [Fintype J]

def ArcOn (R : Space n → Output J → Prop) (r : ℝ → Space n) (u : ℝ → Output J) :=
  (∀ t ∈ Icc (0:ℝ) 1, R (r t) (u t)) ∧
  ContinuousOn (fun t => (r t,u t)) (Icc (0:ℝ) 1) ∧
  intervalGraph true (inputs n J) (fun t => (r t,u t)) ∧
  intervalGraph false (vars n) r ∧ AnalyticOnNhd ℝ r (Ioo (0:ℝ) 1) ∧
  ∃ t ∈ Icc (0:ℝ) 1, u t ≠ u 0

omit [Fintype J] in
theorem line_arc (hr : DefinedOn false (vars n) r U)
    (hu : DefinedOn true (inputs n J) (fun x => (r x,u x)) U)
    (ha : AnalyticOnNhd ℝ r U) (hc : ContinuousOn u U)
    (hR : ∀ x ∈ U, R (r x) (u x))
    {x y : Space p} (hm : MapsTo (mix x y) (Icc (0:ℝ) 1) U) (hne : u x ≠ u y) :
    ArcOn R (r ∘ mix x y) (u ∘ mix x y) := by
  have han := segment_analytic x y
  have ht : ContinuousOn (mix x y) (Icc (0:ℝ) 1) :=
    han.continuousOn.mono (subset_univ _)
  refine ⟨fun t h => hR _ (hm h),
    (ha.continuousOn.comp ht hm).prodMk (hc.comp ht hm),on_segment hu hm,on_segment hr hm,
    ha.comp (han.mono (subset_univ _)) (hm.mono_left Ioo_subset_Icc_self),1,right_mem_Icc.mpr zero_le_one,?_⟩
  have h0 : mix x y 0 = x := by funext i; simp [mix]
  have h1 : mix x y 1 = y := by funext i; simp [mix]
  simpa only [Function.comp_apply,h0,h1] using hne.symm

/-- Local Nash charts over open sets. The last clause is openness onto a
neighborhood in the piece. Neither paths nor point counts occur here. -/
def Regular (X : Set (Space n)) :=
  IsPreconnected X ∧ ∀ x ∈ X, ∃ (p : ℕ) (U : Set (Space p)) (r : Space p → Space n),
    IsOpen U ∧ DefinedOn false (vars n) r U ∧ AnalyticOnNhd ℝ r U ∧ MapsTo r U X ∧
    ∃ a ∈ U, r a = x ∧ ∀ W ∈ 𝓝 a, r '' W ∈ 𝓝[X] x

theorem regular_constant {S X : Set (Space n)} {g : Space n → Output J}
    (hg : DefinedOn true (labelVars J) g S) (hc : ContinuousOn g S)
    (hR : ∀ x ∈ S, R x (g x)) (hn : ¬ HasArc R)
    (hX : Regular X) (hs : X ⊆ S) {x y : Space n} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  apply hX.1.induction₂ (fun a b => g a = g b) _ (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) hx hy
  intro a ha
  obtain ⟨p,U,r,ho,hr,han,hm,w,hw,rfl,hop⟩ := hX.2 a ha
  obtain ⟨ε,hε,hsub⟩ := isOpen_iff.mp ho w hw
  have hms : MapsTo r U S := hm.mono_right hs
  filter_upwards [hop _ (ball_mem_nhds w hε)] with z hz
  obtain ⟨v,hv,rfl⟩ := hz
  by_contra he
  apply hn
  refine ⟨_,_,line_arc hr (lift_formula hr hg hms) han (hc.comp han.continuousOn hms)
    (fun t ht => hR _ (hms ht)) ?_ (show (g ∘ r) w ≠ (g ∘ r) v from he)⟩
  exact fun _ ht => hsub ((convex_ball w ε).add_smul_sub_mem (mem_ball_self hε) hv ht)

end EAC.ResultI.Count.HP
end
