module
public import StrictCharacterRegular14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n d k : ℕ}

theorem dominant_full_tuple {F : α → Vec d} {Y : Set α} (h : AtLeast Y F d) : Dominant Y F := by
  classical
  obtain ⟨u,hu⟩ := h
  let e := Equiv.ofBijective u (Finite.injective_iff_bijective.mp u.injective)
  intro f hf he y
  let inv (z : Vec d) (i : Fin d) := z (e.symm i)
  have hy (z : Vec d) : inv (fun j => z (u j)) = z :=
    funext fun j => congrArg z (e.apply_symm_apply j)
  have hh := hu (fun z => f (inv z)) (hf.comp inv (fun i => Poly.x _))
    (fun p hp => by rw [hy]; exact he p hp) (fun j => y (u j))
  rwa [hy] at hh

theorem rows_lift (C : Rows k n) (u : Fin n → ℝ) :
    integralRows C (liftWeight u) = liftWeight (realRows C u) := by
  ext1 j
  rw [integralRows_apply]
  exact (lin_liftWeight (C j) u).trans (congrArg (fun x : ℝ => (x:ℂ)) (realRows_coord C u j).symm)

theorem complex_kernel_onto {C : Rows d n} {A : Rows k n}
    (hr : Function.Surjective (fun x : (realRows A).ker => realRows C x.val)) :
    Function.Surjective (fun x : (integralRows A).ker => integralRows C x.val) := by
  intro y
  obtain ⟨u,hu⟩ := hr (fun i => (y i).re)
  obtain ⟨v,hv⟩ := hr (fun i => (y i).im)
  change realRows C u.val = _ at hu
  change realRows C v.val = _ at hv
  let x := liftWeight u.val + Complex.I • liftWeight v.val
  have hz : liftWeight (0 : Fin k → ℝ) = 0 := by ext j; simp [liftWeight]
  have hx : x ∈ (integralRows A).ker := by
    change integralRows A (liftWeight u.val + Complex.I • liftWeight v.val) = 0
    rw [map_add,map_smul,rows_lift,rows_lift,show realRows A u.val = 0 from u.2,
      show realRows A v.val = 0 from v.2,hz,smul_zero,add_zero]
  refine ⟨⟨x,hx⟩,?_⟩
  change integralRows C (liftWeight u.val + Complex.I • liftWeight v.val) = y
  rw [map_add,map_smul,rows_lift,rows_lift,hu,hv]
  funext j
  apply Complex.ext <;> simp [liftWeight,Complex.mul_re,Complex.mul_im]

/-- A dominant integral character quotient whose two-dimensional kernel is
contained in the additive span already supplies a transverse regular flat. -/
theorem goodCone_character {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (h : FiberModel V R W) (hx : InitialComponent V X) (C : Rows d (d+2))
    (dom : Dominant W (fun p => monMap C p.2)) (sub : (integralRows C).ker ≤ Submodule.span ℂ X) :
    GoodDirection W X := by
  obtain ⟨A,hi,reg,onto⟩ := regular_flat_character h.closed h.irred C dom (by simpa using h.codim.2)
  have complex := complex_kernel_onto onto
  refine ⟨A,hi,projected_dominance hx.2.1 hx.2.2.2.2.2 ?_,reg⟩
  apply top_unique
  intro y _
  obtain ⟨z,hz⟩ := hi y
  obtain ⟨v,hv⟩ := complex (integralRows C z)
  change integralRows C v.val = _ at hv
  refine ⟨z-v.val,sub (show integralRows C (z-v.val) = 0 by rw [map_sub,hv,sub_self]),?_⟩
  rw [map_sub,show integralRows A v.val = 0 from v.2,sub_zero,integralRows_apply,hz]

/-- Independent integer equations cutting out the additive plane force the
complementary character tuple to be algebraically dominant by FiberTest. -/
theorem rational_plane_quotient {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (h : FiberModel V R W) (test : FiberTest W X) (C : Rows d (d+2)) (ind : Indep C)
    (ann : Annihilates X C) : Dominant W (fun p => monMap C p.2) := by
  by_cases hd : d = 0
  · subst d
    intro f _ hz y
    obtain ⟨p,hp⟩ := h.irred.1
    rw [Subsingleton.elim y (monMap C p.2)]
    exact hz p hp
  rcases test d (by omega) (by omega) C ind with ⟨pos,_⟩|hd
  · exact (const_not_one (c := 0) ann pos).elim
  · exact dominant_full_tuple hd

end EAC.ResultI.StrictCone
end
