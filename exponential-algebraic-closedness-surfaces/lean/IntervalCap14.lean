module
public import FibreCap14
public import VectorSmoothClock14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo Capture14 Trace14 SurfaceCount SurfaceSigns FibreJoint14
variable {I : Type} {p : ℕ} {b : Bool}
def hscale (a l : ℝ) (z : Space (p+1)) := Local.put (a+l*z 0) (Fin.tail z)

theorem hscale_form (a l : ℝ) {z : α→Space (p+1)} {U : Set (α→ℂ)} (hz : V b U z) :
    V b U (fun t=>hscale a l (z t)) :=
  putTerms (Ruled.add_term (c a) (Ruled.mul_term (c l) (hz 0))) (fun j=>hz j.succ)

theorem hscale_diff (a l : ℝ) (z : Space (p+1)) : DifferentiableAt ℝ (hscale a l) z := by
  apply differentiableAt_pi.mpr
  intro j;cases j using Fin.cases with
  | zero => change DifferentiableAt ℝ (fun z:Space (p+1)=>a+l*z 0) _;fun_prop
  | succ j => exact (differentiable_apply j.succ).differentiableAt

theorem hscale_xder (a l t : ℝ) (v : Space p) (f : Space (p+1)→ℝ)
    (hd : DifferentiableAt ℝ f (Local.put (a+l*t) v)) :
    xder (f ∘ hscale a l) t v = l*xder f (a+l*t) v := by
  have tr : HasDerivAt (fun u : ℝ=>Local.put u v) (SurfaceSigns.axis (0:Fin (p+1))) (a+l*t) := by
    apply hasDerivAt_pi.mpr;intro j;cases j using Fin.cases with
    | zero => simpa [SurfaceSigns.axis,Local.put] using (hasDerivAt_id' (a+l*t))
    | succ j => simpa [SurfaceSigns.axis,Local.put] using (hasDerivAt_const (a+l*t) (v j))
  have hf := hd.hasFDerivAt.comp_hasDerivAt (a+l*t) tr
  have e : HasDerivAt (fun u:ℝ=>f (Local.put (a+l*u) v)) (l*deriv (fun w=>f (Local.put w v)) (a+l*t)) t := by
    have ha := ((hasDerivAt_id' t).const_mul l).const_add a
    have HH := hf.differentiableAt.hasDerivAt.comp t ha
    convert HH using 1 <;> simp [Function.comp_def] <;> ring
  unfold xder delta
  simp_rw [head_update]
  exact e.deriv

theorem exists_cap_interval [Fintype I] (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ}
    (hf : SliceGraph b f) (x : I→ℝ) {a c : ℝ} (hac : a<c) (A M : ℕ)
    (H : ∀s∈Ioo a c, ∀v,cube v→ |f x (Local.put s v)|≤A ∧ DifferentiableAt ℝ (f x) (Local.put s v) ∧
      ∀j : Fin p,|delta j.succ (f x) (Local.put s v)|≤M) :
    ∃s∈Ioo a c, BddAbove (values (f x) s) := by
  let l := c-a
  let aff := fun t:ℝ=>a+l*t
  have hl : 0<l := sub_pos.mpr hac
  have affIn {t:ℝ} (ht : unit t) : aff t∈Ioo a c := by
    dsimp [aff];constructor
    · linarith [mul_pos hl ht.1]
    have hh := mul_lt_mul_of_pos_left ht.2 hl
    dsimp [l] at *;linarith
  let g := fun (x : I→ℝ) (z : Space (p+1)) => f x (hscale a l z)/(A+1:ℝ)
  have hg : SliceGraph b g :=
    normalize_form (h:=fun x z => f x (hscale a l z)) (fun hx hz hy=>hf hx (hscale_form a l hz) hy) A
  have pos : 0 < (A:ℝ)+1 := by positivity
  have Hp {t : ℝ} (ht : unit t) {v : Space p} (hv : cube v) := H (aff t) (affIn ht) v hv
  have HH := exceptional un (fun y => y=x) hg M
  obtain ⟨K,Q⟩ := HH (by
    intro d hd;subst d;intro t v ht hv
    change |f x (Local.put (aff t) v)/((A:ℝ)+1)|≤1
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul];linarith [(Hp ht hv).1])
    (by
      intro d hd;subst d;intro z hz
      have Ht := (Hp (t:=z 0) (hz 0) (v:=Fin.tail z) (fun j=>hz j.succ)).2.1
      change DifferentiableAt ℝ (fun u=>(f x ∘ hscale a l) u / ((A:ℝ)+1)) z
      simp only [div_eq_mul_inv]
      exact (Ht.comp z (hscale_diff a l z)).mul (differentiableAt_const _))
    (by
      intro d hd;subst d;intro z hz j
      rw [←put_tail z]
      change |delta j.succ (fun w=> f x (hscale a l w)/(A+1:ℝ)) (Local.put (z 0) (Fin.tail z))|≤M
      rw [normalize_der,delta_leaf,abs_div,abs_of_pos pos,div_le_iff₀ pos]
      have h := (Hp (t:=z 0) (hz 0) (v:=Fin.tail z) (fun k=>hz k.succ)).2.2 j
      rw [delta_leaf] at h
      have HH : (0:ℝ)≤(M:ℝ)*A := by positivity
      exact h.trans (by rw [mul_add,mul_one];linarith))
  have existsGood : ∃ t,unit t ∧ BddAbove (values (g x) t) := by
    by_contra! hn
    obtain ⟨S,hs,eq⟩ := (Ioo_infinite (zero_lt_one : (0:ℝ)<1)).exists_subset_card_eq (K+1)
    have Hcard := Q x rfl S (fun t ht=>⟨hs ht,hn t (hs ht)⟩)
    omega
  obtain ⟨t,ht,B,hB⟩ := existsGood
  refine ⟨_,affIn ht,((A+1:ℝ)/l)^2*B,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have he : xder (g x) t v = l*xder (f x) (aff t) v / ((A:ℝ)+1) := by
    change delta 0 (fun z=>(f x ∘ hscale a l) z/(A+1:ℝ)) _ = _
    rw [normalize_der];exact congrArg (· / ((A:ℝ)+1)) (hscale_xder a l t v (f x) (Hp ht hv).2.1)
  have Hcap := hB (show (xder (g x) t v)^2 ∈ values (g x) t from ⟨v,hv,rfl⟩)
  rw [he] at Hcap
  convert mul_le_mul_of_nonneg_left Hcap (sq_nonneg (((A:ℝ)+1)/l)) using 1
  field_simp <;> ring
end EAC.ResultI.Count.HP.Uniform.ManyCapture14
