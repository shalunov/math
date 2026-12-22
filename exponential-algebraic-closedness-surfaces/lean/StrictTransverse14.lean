module
public import StrictConeProjection14
public import StrictTropSpan14
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n k d : ℕ}

/-- Every linear functional on the constant-coordinate finite affine space
is a polynomial in the exact challenge presentation. -/
theorem poly_linear (f : Vec n →ₗ[ℂ] ℂ) : Poly (fun x => f x) := by
  classical
  have h (x : Vec n) : f x = ∑ i, x i * f (Pi.single i 1) := by
    calc
      f x = f (∑ i, Pi.single i (x i)) := congrArg f (Finset.univ_sum_single x).symm
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_eq_mul, ← f.map_smul]
        congr 1
        ext j
        by_cases he : i = j <;> simp [he]
  exact (funext h).symm ▸ Poly.finsum Finset.univ _ (fun i => (Poly.x i).mul (Poly.c _))

theorem dominant_spans {S : Set α} {F : α → Vec n} (h : Dominant S F) :
    Submodule.span ℂ (F '' S) = ⊤ := by
  apply top_unique
  intro x _
  by_contra hn
  obtain ⟨f,hx,hf⟩ := Submodule.exists_le_ker_of_notMem hn
  exact hx (h _ (poly_linear f) (fun s hs => hf (Submodule.subset_span ⟨s,hs,rfl⟩)) x)

theorem finrank_span_lower {X : Set (Vec n)} (h : AtLeast X id d) :
    d ≤ finrank ℂ (Submodule.span ℂ X) := by
  obtain ⟨s,hs⟩ := h
  let F : Vec n →ₗ[ℂ] Vec d := LinearMap.pi fun j => LinearMap.proj (s j)
  have hmap : (Submodule.span ℂ X).map F = ⊤ := by
    rw [Submodule.map_span]
    exact dominant_spans hs
  have hh := Submodule.finrank_map_le F (Submodule.span ℂ X)
  calc
    d = finrank ℂ (⊤ : Submodule ℂ (Vec d)) := by simp
    _ = finrank ℂ ((Submodule.span ℂ X).map F) := congrArg (fun T : Submodule ℂ (Vec d) => finrank ℂ T) hmap.symm
    _ ≤ _ := hh

def integralRows (A : Rows k n) : Vec n →ₗ[ℂ] Vec k :=
  LinearMap.pi fun j => ∑ i, (A j i : ℂ) • (LinearMap.proj i : Vec n →ₗ[ℂ] ℂ)

@[simp] theorem integralRows_apply (A : Rows k n) (z : Vec n) :
    integralRows A z = addMap A z := by
  funext i
  simp [integralRows,lin,addMap,LinearMap.sum_apply]

/-- Dominance onto the two-dimensional target only needs the image to span
that target, not the source cone to span its whole ambient affine space. -/
theorem projected_dominance {X : Set (Vec n)} (hp : ClosedPrime X)
    (hcone : ∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X)
    {A : Rows 2 n} (hfull : (Submodule.span ℂ X).map (integralRows A) = ⊤) :
    Dominant X (addMap A) := by
  classical
  let F := integralRows A
  let Y := F '' X
  let Z := StrictInitial.hull Y
  have line (j : Fin 2) : Poly (fun x => F x j) := poly_linear ((LinearMap.proj j).comp F)
  have prime : ClosedPrime Z := by
    apply StrictInitial.hull_prime (hp.1.image F)
    intro f g hf hg he
    have hh := hp.2.2 _ _ (hf.comp F line) (hg.comp F line) (fun x hx => he _ ⟨x,hx,rfl⟩)
    exact hh.imp (fun h _ ⟨x,hx,e⟩ => e ▸ h x hx) (fun h _ ⟨x,hx,e⟩ => e ▸ h x hx)
  have cone (z : Vec 2) (hz : z ∈ Z) (t : ℂ) (ht : t ≠ 0) : t • z ∈ Z := by
    intro f hf he
    exact hz _ (hf.comp (fun y : Vec 2 => t • y) (fun j => (Poly.c t).mul (Poly.x j))) (by
      rintro _ ⟨x,hx,rfl⟩
      exact he _ ⟨_,hcone _ hx t ht,F.map_smul t x⟩)
  have sp : Submodule.span ℂ Z = ⊤ := by
    apply top_unique
    rw [← hfull,Submodule.map_span]
    exact Submodule.span_mono (StrictInitial.subset_hull Y)
  have hz := no_curve_projection prime cone sp (A := 1) (fun z => ⟨z,add_one _⟩)
  intro f hf he z
  exact hz f hf (fun x hx => by
    rw [add_one]
    exact hx f hf (by rintro _ ⟨q,hq,rfl⟩; simpa [F] using he q hq)) z

def liftWeight (w : Fin n → ℝ) : Vec n := fun i => (w i : ℂ)

theorem lin_liftWeight (a : Row n) (w : Fin n → ℝ) :
    lin a (liftWeight w) = (wt a w : ℂ) := by simp [lin,liftWeight,wt]

theorem complex_radial_kernel {w : Fin n → ℝ} {A : Rows k n}
    (hk : ∀ z, (∀ j, wt (A j) z = 0) ↔ ∃ t : ℝ, z = t • w)
    {z : Vec n} (hz : addMap A z = 0) : ∃ t : ℂ, z = t • liftWeight w := by
  have he (j) : lin (A j) z = 0 := congrFun hz j
  have hRe (j) : wt (A j) (fun i => (z i).re) = 0 := by
    simpa [lin,wt,Complex.mul_re] using congrArg Complex.re (he j)
  have hIm (j) : wt (A j) (fun i => (z i).im) = 0 := by
    simpa [lin,wt,Complex.mul_im] using congrArg Complex.im (he j)
  obtain ⟨r,hr⟩ := (hk _).mp hRe
  obtain ⟨s,hs⟩ := (hk _).mp hIm
  refine ⟨⟨r,s⟩,funext fun i => Complex.ext ?_ ?_⟩
  · simpa [liftWeight,Complex.mul_re] using congrFun hr i
  · simpa [liftWeight,Complex.mul_im] using congrFun hs i

/-- Every tropical weight outside the additive linear span supplies a
good direction on the toric curve, with no restriction on the cone's span. -/
theorem good_outside {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) (hx : InitialComponent V X)
    {w : Fin 3 → ℝ} (hw : w ∈ Trop W) (hn : liftWeight w ∉ Submodule.span ℂ X) :
    GoodDirection W X := by
  classical
  let H := Submodule.span ℂ X
  have wn : w ≠ 0 := by rintro rfl; exact hn H.zero_mem
  obtain ⟨A,hi,hf,hk⟩ := regular_curve_point h.closed h.codim.2 hw wn
  let F := integralRows A
  let G := F.comp H.subtype
  have inj : Function.Injective G := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨c,hc⟩ := complex_radial_kernel hk (z := (z : Vec 3)) (show G z = 0 from hz)
    by_cases e : c = 0
    · exact Subtype.ext (by simpa [e] using hc)
    · apply False.elim
      apply hn
      have hh := H.smul_mem c⁻¹ z.2
      rw [hc,smul_smul,inv_mul_cancel₀ e,one_smul] at hh
      exact hh
  have hdim := finrank_span_lower hx.2.2.2.1
  have hfG := LinearMap.finrank_range_of_inj inj
  have hmap : H.map F = ⊤ := by
    have e : LinearMap.range G = H.map F := by simp [G,LinearMap.range_comp]
    rw [← e]
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    simpa [hfG,H] using hdim
  exact ⟨A,hi,projected_dominance hx.2.1 hx.2.2.2.2.2 hmap,⟨w,hf⟩⟩

end EAC.ResultI.StrictCone
end
