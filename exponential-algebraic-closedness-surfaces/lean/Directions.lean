module
public import Corner
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

def Leading (p : ℂ → ℂ) (d : ℕ) (a : ℂ) :=
  Tendsto (fun z => z^d * p z) (𝓝[≠] (0 : ℂ)) (𝓝 a)

theorem polar_lead {p : ℂ → ℂ} (hm : MeromorphicAt p 0) (hp : polar p) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : ℂ, b ≠ 0 ∧ Leading p d b := by
  unfold polar at hp
  obtain ⟨m,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hp)
  have hm' : m < 0 := WithTop.coe_lt_coe.mp (he.symm ▸ hp : (↑m : WithTop ℤ) < ↑(0:ℤ))
  obtain ⟨g,hg,h0,he'⟩ := (meromorphicOrderAt_eq_int_iff hm).mp he.symm
  refine ⟨(-m).toNat,by omega,g 0,h0,?_⟩
  apply (hg.continuousAt.continuousWithinAt (s := {0}ᶜ)).congr'
  filter_upwards [he',self_mem_nhdsWithin] with z hz hne
  change z ≠ 0 at hne
  rw [hz,sub_zero,smul_eq_mul,← mul_assoc,← zpow_natCast,← zpow_add₀ hne,
    show ((-m).toNat:ℤ) + m = 0 by omega,zpow_zero,one_mul]

theorem dense_direction {d : ℕ} {b : ℂ} (hd : 0 < d) (hb : b ≠ 0) (u : ℂ) :
    Dense {w | lead d b (w+u) ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨w,hw,hwu⟩ := (dense_compl_singleton (-u)).exists_mem_open ho hne
  have hn : w+u ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  let v := (b*(d:ℂ)*(w+u)^(d-1))⁻¹
  have he : b * ((d:ℂ) * (w+u)^(d-1) * v) = 1 := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hb (by exact_mod_cast hd.ne'))
      (pow_ne_zero _ hn))
  have h := lead_deriv d b (w+u) v
  rw [he,Complex.one_re] at h
  by_contra hf
  have heq : (fun t : ℝ => lead d b (w+u+t*v)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : Continuous (fun t : ℝ => w+t*v) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (ho.mem_nhds
      (show w+((0:ℝ):ℂ)*v ∈ U by simpa))] with t ht
    rw [add_right_comm w]
    exact by_contra fun he' => hf ⟨w+t*v,ht,he'⟩
  exact one_ne_zero (h.deriv.symm.trans (heq.deriv_eq.trans (deriv_const _ _)))

variable {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}
def RegularDirection (p : ι → ℂ → ℂ) (w : ℂ) :=
  ∀ i j, i ≠ j → ∃ e : ℕ, 0 < e ∧ ∃ c, Leading (p i - p j) e c ∧ lead e c w ≠ 0

omit [Nonempty ι] in
theorem good_directions {p : ι → ℂ → ℂ} (hp : ∀ i, MeromorphicAt (p i) 0)
    (sep : ∀ i j, i ≠ j → polar (p i - p j)) (u : ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ Dense U ∧ ∀ w ∈ U, RegularDirection p (w+u) := by
  classical
  let J := {ij : ι × ι // ij.1 ≠ ij.2}
  have hh (j : J) := polar_lead ((hp j.val.1).sub (hp j.val.2)) (sep _ _ j.property)
  choose e he c hc hg using hh
  let P := fun j => {w | lead (e j) (c j) (w+u) ≠ 0}
  have hP (j : J) : IsOpen (P j) := isOpen_ne_fun (by unfold lead; fun_prop) continuous_const
  refine ⟨⋂ j, P j,isOpen_iInter_of_finite hP,
    dense_iInter_of_isOpen hP (fun j => dense_direction (he j) (hc j) u),?_⟩
  intro w hw i j hij
  let l : J := ⟨(i,j),hij⟩
  exact ⟨e l,he l,c l,hg l,mem_iInter.mp hw l⟩

theorem choose_corner (hd : 0 < d) {a : ι → ℂ} (hdif : ∃ i j, a i ≠ a j)
    {p : ι → ℂ → ℂ} (hp : ∀ i, MeromorphicAt (p i) 0)
    (sep : ∀ i j, i ≠ j → polar (p i - p j)) (K : ℝ) :
    ∃ w u : ℂ, 5/4 < ‖w‖ ∧ ‖w‖ < 7/4 ∧ ‖u‖ < 1/32 ∧
      RegularDirection p w ∧ RegularDirection p (w+u) ∧ RegularDirection p (w-u) ∧
      2*envelope d a w + K*‖u‖^2 < envelope d a (w+u) + envelope d a (w-u) := by
  obtain ⟨z,u,hz,hu,h⟩ := corner hd a hdif K
  obtain ⟨U,hU,dU,fU⟩ := good_directions hp sep 0
  obtain ⟨V,hV,dV,fV⟩ := good_directions hp sep u
  obtain ⟨W,_,dW,fW⟩ := good_directions hp sep (-u)
  have hD := (dU.inter_of_isOpen_left dV hU).inter_of_isOpen_left dW (hU.inter hV)
  let B := {w : ℂ | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4 ∧
    2*envelope d a w + K*‖u‖^2 < envelope d a (w+u) + envelope d a (w-u)}
  have hB : IsOpen B := by
    have ht := env_cont d a
    exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt
        ((continuous_const.mul ht).add continuous_const)
        ((ht.comp (continuous_id.add continuous_const)).add (ht.comp (continuous_id.sub continuous_const)))))
  obtain ⟨w,⟨⟨hw,hv⟩,hx⟩,hl,hr,hg⟩ := hD.exists_mem_open hB ⟨z,by linarith,by linarith,h⟩
  exact ⟨w,u,hl,hr,hu,by simpa using fU w hw,fV w hv,by simpa [sub_eq_add_neg] using fW w hx,hg⟩
end EAC.ResultI
end
