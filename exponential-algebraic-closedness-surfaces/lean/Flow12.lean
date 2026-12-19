module
public import Close11
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path.RealSigns

def Near (f : ℝ → ℝ) (a c : ℝ) := ∀ᶠ x in 𝓝[≠] a, f x = c
def Flat (f : ℝ → ℝ) (a : ℝ) := ∃ c, Near f a c
def Flow (f F : ℝ → ℝ) (a : ℝ) :=
  ((∃ c, Tendsto f (𝓝[≠] a) (𝓝 c)) ∧ Flat F a) ∨
  (Tendsto (fun x => (f x)⁻¹) (𝓝[≠] a) (𝓝 0) ∧
   (∀ᶠ x in 𝓝[≠] a, f x ≠ 0) ∧ Flat (fun x => sgn (f x) - F x) a)

/-- F is a primitive of twice the signed jumps. Values on poles do not enter. -/
def Index (f : ℝ → ℝ) (n : ℝ) :=
  ∃ (F : ℝ → ℝ) (l r : ℝ), (∀ᶠ x in atBot, F x = l) ∧ (∀ᶠ x in atTop, F x = r) ∧
    r - l = 2*n ∧ ∀ a, Flow f F a

variable {f g F : ℝ → ℝ} {a c d n : ℝ}

theorem Near.unique (h : Near f a c) (j : Near f a d) : c = d := by
  obtain ⟨x,hx,hx'⟩ := (h.and j).exists
  exact hx.symm.trans hx'

theorem Near.around (h : Near f a c) : ∀ᶠ x in 𝓝 a, Near f x c := by
  obtain ⟨s,ho,ha,hs⟩ := mem_nhdsWithin.mp h
  filter_upwards [ho.mem_nhds ha] with x hx
  by_cases e : x = a
  · exact e.symm ▸ h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx), eventually_ne_nhdsWithin e]
    with y hy hne
  exact hs ⟨hy,hne⟩

theorem flat_ends (h : ∀ a, Flat f a) (l : ∀ᶠ x in atBot, f x = c)
    (r : ∀ᶠ x in atTop, f x = d) : c = d := by
  let S := {a | Near f a c}
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      obtain ⟨b,hb⟩ := h x
      exact hb.around.mono fun y hy hys => hx (show Near f x c from hy.unique hys ▸ hb)
    exact isOpen_iff_mem_nhds.mpr fun _ hx => Near.around hx
  obtain ⟨a,ha⟩ := eventually_atBot.1 l
  obtain ⟨b,hb⟩ := eventually_atTop.1 r
  have h0 : a-1 ∈ S := by
    change Near f _ _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show a-1 < a by linarith))]
      with x hx
    exact ha x (le_of_lt hx)
  have h1 : Near f (b+1) c := show b+1 ∈ S by rw [cl.eq_univ ⟨_,h0⟩]; trivial
  apply h1.unique
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show b < b+1 by linarith))]
    with x hx
  exact hb x (le_of_lt hx)

theorem sgn_inv (x : ℝ) : sgn x⁻¹ = sgn x := by simp [sgn]

theorem sgn_div (x y : ℝ) : sgn (x/y) = sgn x * sgn y := by
  rw [div_eq_mul_inv,← sgn_mul,sgn_inv]

theorem sign_limit {l : Filter ℝ} (h : Tendsto f l (𝓝 c)) (hn : c ≠ 0) :
    ∀ᶠ x in l, sgn (f x) = sgn c := by
  rcases hn.lt_or_gt with hc|hc
  · filter_upwards [h.eventually_lt_const hc] with x hx
    simp [sgn,hc,hx,hc.not_gt,hx.not_gt]
  filter_upwards [h.eventually_const_lt hc] with x hx
  simp [sgn,hc,hx]

theorem Flow.flip (h : Flow f F a) (hn : ∀ᶠ x in 𝓝[≠] a, f x ≠ 0) :
    Flow (fun x => (f x)⁻¹) (fun x => sgn (f x) - F x) a := by
  rcases h with ⟨⟨b,hb⟩,u,hu⟩|⟨h,_,j⟩
  · by_cases e : b = 0
    · subst b
      right
      simp only [inv_inv,sgn_inv,sub_sub_cancel,ne_eq,inv_eq_zero]
      exact ⟨hb,hn,u,hu⟩
    left
    refine ⟨⟨_,hb.inv₀ e⟩,sgn b-u,?_⟩
    filter_upwards [sign_limit hb e,hu] with x hx hx'
    exact congrArg₂ (· - ·) hx hx'
  exact .inl ⟨⟨_,h⟩,j⟩

theorem Index.flip (h : Index f n) (hn : ∀ a, ∀ᶠ x in 𝓝[≠] a, f x ≠ 0)
    (hl : ∀ᶠ x in atBot, sgn (f x) = c) (hr : ∀ᶠ x in atTop, sgn (f x) = d) :
    Index (fun x => (f x)⁻¹) ((d-c)/2-n) := by
  obtain ⟨F,l,r,le,re,e,H⟩ := h
  refine ⟨fun x => sgn (f x) - F x,c-l,d-r,?_,?_,by linarith,fun a => (H a).flip (hn a)⟩
  · filter_upwards [hl,le] with x hx rx
    rw [hx,rx]
  filter_upwards [hr,re] with x hx rx
  rw [hx,rx]
end EAC.ResultI.Count.HP.Path.RealSigns
end
