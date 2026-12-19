module
public import Coeff12
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns
open scoped Classical
variable {α : Type} {A : Params α} {f g h : α → ℝ} {p q : α → ℝ[X]}

theorem Step.const (A : Params α) (c : ℝ) : Step A (fun _ => c) := fun _ k => k c

theorem Step.branch {P : α → Prop} (hp : Semi A P) (hf : Step A f) (hg : Step A g) :
    Step A (fun x => if P x then f x else g x) := by
  intro B k
  apply ((hp.conj (hf B k)).disj (hp.neg.conj (hg B k))).congr
  intro x
  by_cases e : P x <;> simp [e]

theorem Step.flip (hf : Step A f) (hg : Step A g) (hh : Step A h) :
    Step A (fun x => (f x - g x)/2 - h x) := by
  intro B k
  apply hf (fun x u => B x ((u - g x)/2 - h x))
  intro u
  apply hg (fun x v => B x ((u - v)/2 - h x))
  intro v
  exact hh (fun x w => B x ((u - v)/2 - w)) (fun _ => k _)

/-- Obtain the limiting signs by the proved one-sided coefficient test at zero. -/
theorem edge_sign {u : α × ℝ → ℝ} (h : Frac (up A) u) (d : ℝ) :
    ∃ s : α → ℝ, Step A s ∧ ∀ x, ∀ᶠ t in 𝓝[>] (0:ℝ), sgn (u (x,t*d)) = s x := by
  obtain ⟨P,hP,kP⟩ := side h.pos d
  obtain ⟨N,hN,kN⟩ := side (h.lt (regular ((up A).const 0))) d
  refine ⟨_,Step.branch (at_zero hP) (.const _ 1)
    (Step.branch (at_zero hN) (.const _ (-1)) (.const _ 0)),fun x => ?_⟩
  filter_upwards [kP x 0,kN x 0] with t ht hn
  simp only [zero_add] at ht hn
  simp only [sgn,ht,hn]

theorem ends (hp : Coeffs A p) (hq : Coeffs A q) :
    ∃ l r : α → ℝ, Step A l ∧ Step A r ∧ ∀ x,
      (∀ᶠ t in atBot, sgn (ratio (p x) (q x) t) = l x) ∧
      (∀ᶠ t in atTop, sgn (ratio (p x) (q x) t) = r x) := by
  have ht : Frac (up A) (fun z => z.2⁻¹) :=
    (regular (A := up A) (f := Prod.snd) Poly.var).inv
  have h := (hp.value ht).div (hq.value ht)
  obtain ⟨l,hl,le⟩ := edge_sign h (-1)
  obtain ⟨r,hr,re⟩ := edge_sign h 1
  refine ⟨l,r,hl,hr,fun x => ⟨?_,?_⟩⟩
  · filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_neg_atBot_atTop).eventually
      (le x)] with t he
    simpa [ratio,Function.comp_def] using he
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually (re x)] with t he
  simpa [ratio] using he
end EAC.ResultI.Count.HP.Path.RealSigns
end
