module
public import Minimum
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI
variable {m n : ℕ}

/-- An ordinary complex analytic local statement. There are m equations on
an (m+1)-fold, and there is no smoothness or Jacobian-rank assumption. -/
def ArcAt (V : Set (Point (m+1))) (p : Point (m+1)) :=
  ∀ F : Point (m+1) → Vec m, (∀ᶠ y in 𝓝 p, DifferentiableAt ℂ F y) → F p = 0 →
    ∃ γ : ℂ → Point (m+1), Disc γ ∧ γ 0 = p ∧ (∃ᶠ z in 𝓝 (0 : ℂ), γ z ≠ p) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ V ∧ F (γ z) = 0

def AnalyticSection :=
  ∀ m, ∀ V : Set (Point (m+1)), ClosedG V → Irred V → Fold V → ∀ p ∈ V, ArcAt V p

theorem line_of_arc {V : Set (Point (m+1))} {p : Point (m+1)} (h : ArcAt V p)
    {D : Point (m+1) → Vec (m+1)} (hd : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ D y)
    (hne : D p ≠ 0) : LineDisc V D p := by
  obtain ⟨j,hj⟩ : ∃ j, D p j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let r := fun y => D y j * (D p j)⁻¹
  let F := fun y i => D y (j.succAbove i) - r y * D p (j.succAbove i)
  have hr : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ r y := by
    filter_upwards [hd] with y hy
    exact ((differentiableAt_apply _ _).comp y hy).mul_const _
  have hf : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ F y := by
    filter_upwards [hd,hr] with y hy hr'
    refine differentiableAt_pi.mpr fun i => ?_
    exact ((differentiableAt_apply _ _).comp y hy).sub (hr'.mul_const _)
  have hp : r p = 1 := mul_inv_cancel₀ hj
  obtain ⟨γ,hγ,h0,hne',hz⟩ := h F hf (by funext i; simp [F,hp])
  have hcont : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 p) := by
    rw [← h0]
    exact hγ.self_of_nhds.continuousAt
  refine ⟨γ,r ∘ γ,hγ,h0,hne',?_,by simp [h0,hp],?_⟩
  · filter_upwards [hγ,hcont.eventually hr] with z hz' hr'
    exact hr'.comp z hz'
  · filter_upwards [hz] with z ht
    refine ⟨ht.1,?_⟩
    funext i
    by_cases hji : i = j
    · subst i
      change D (γ z) j = D (γ z) j * (D p j)⁻¹ * D p j
      rw [mul_assoc,inv_mul_cancel₀ hj,mul_one]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hji
    exact sub_eq_zero.mp (congrFun ht.2 l)

theorem local_section_of_analytic (h : AnalyticSection) : LocalSection := by
  intro n hn V hc hi hf p hp D hd hne
  cases n with
  | zero => omega
  | succ m => exact line_of_arc (h m V hc hi hf p hp) hd hne

/-- The main graph and transformed difference have the same zeros on
the compact piece. The requested parent condition holds throughout it. -/
def TestRegion (V : Set (Point n)) (R : Point n → Prop) :=
  ∃ K D v, Region V K D v ∧ (∀ p ∈ K, R p) ∧
    ∀ p ∈ K, D p = 0 ↔ p = graph p.1

def BadGerm (V : Set (Point n)) :=
  ∃ p ∈ V, ∃ D : Point n → Vec n, (∀ᶠ y in 𝓝 p, DifferentiableAt ℂ D y) ∧
    D p ≠ 0 ∧ ¬ LineDisc V D p

theorem test_obstruction {V : Set (Point n)} {R : Point n → Prop}
    (hbad : ¬ Served V R) (ht : TestRegion V R) : BadGerm V := by
  obtain ⟨K,D,v,reg,good,eq⟩ := ht
  rcases minimum_alternative reg with ⟨p,hp,hz⟩|⟨p,hp,hl,hne,h⟩
  · have e := (eq p hp).mp hz
    exact (hbad ⟨p.1,e ▸ reg.sub hp,e ▸ good p hp⟩).elim
  · exact ⟨p,reg.sub hp,D,reg.hol p hp hl,hne,h⟩

theorem no_arc {V : Set (Point (m+1))} (h : BadGerm V) : ∃ p ∈ V, ¬ ArcAt V p := by
  obtain ⟨p,hp,D,hd,hne,h⟩ := h
  exact ⟨p,hp,fun ha => h (line_of_arc ha hd hne)⟩
end EAC.ResultI
end
