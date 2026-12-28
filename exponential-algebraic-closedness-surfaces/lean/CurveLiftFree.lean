module
public import CurveLiftGeometry

@[expose] public section
noncomputable section
namespace EAC.CurveLift

variable {n k : ℕ} {V : Set (Point n)} {f : (Coord n → ℂ) → ℂ}

/-- A polynomial test on a paired image remains nonzero somewhere on every
nonempty principal open of an irreducible variety. -/
theorem paired_nonzero_on_open (hc : ClosedG V) (hi : Irred V) (hf : Poly f)
    (hn : ∃ p ∈ V, f (coords p) ≠ 0) (A : Rows k n)
    {g : (Coord k → ℂ) → ℂ} (hg : Poly g)
    (hw : ∃ p ∈ V, g (coords (pairMap A p)) ≠ 0) :
    ∃ p ∈ V, f (coords p) ≠ 0 ∧ g (coords (pairMap A p)) ≠ 0 := by
  obtain ⟨u, d, hu, _, hrep⟩ := clear_pair A hg
  by_contra! h
  have hz (p : Point n) (hp : p ∈ V) : f (coords p) * u (coords p) = 0 := by
    by_cases hfp : f (coords p) = 0
    · rw [hfp, zero_mul]
    · rw [← (hrep p (hc.1 p hp)).2, h p hp hfp, zero_mul, mul_zero]
  rcases hi.2 f u hf hu hz with hzero | hzero
  · obtain ⟨p,hp,hp'⟩ := hn
    exact hp' (hzero p hp)
  · obtain ⟨p,hp,hp'⟩ := hw
    exact hp' ((mul_eq_zero.mp ((hrep p (hc.1 p hp)).2.trans (hzero p hp))).resolve_right
      (hrep p (hc.1 p hp)).1)

private theorem lin_lift (a : Row (n+1)) (p : Point n) (t : ℂ) :
    lin a (liftPoint f p t).1 = (a 0 : ℂ) * t + lin (Fin.tail a) p.1 := by
  simp [lin, liftPoint, Fin.sum_univ_succ, Fin.tail]

private theorem chi_lift (a : Row (n+1)) (p : Point n) (t : ℂ) :
    chi a (liftPoint f p t).2 =
      (t * f (coords p)) ^ a 0 * chi (Fin.tail a) p.2 := by
  simp [chi, liftPoint, Fin.prod_univ_succ, Fin.tail]

/-- Every nonzero integral row is nonconstant on both coordinates of the
lift when the original variety is free. -/
theorem free (hV : Hyp V) (hf : Poly f) (hn : ∃ p ∈ V, f (coords p) ≠ 0) :
    Free (variety V f) := by
  classical
  intro a ha c
  by_cases head : a 0 = 0
  · have tail : Fin.tail a ≠ 0 := by
      intro h
      apply ha
      funext i
      exact Fin.cases head (fun j => congrFun h j) i
    obtain ⟨ha',hm'⟩ := hV.2.2.1 (Fin.tail a) tail c
    let A : Rows 1 n := fun _ => Fin.tail a
    constructor
    · obtain ⟨p,hp,hfp,hp'⟩ := paired_nonzero_on_open hV.1 hV.2.1 hf hn A
        ((Poly.x (Sum.inl (0 : Fin 1))).sub (Poly.c c))
        (ha'.imp (fun p ⟨hp,h⟩ => ⟨hp, sub_ne_zero.mpr h⟩))
      refine ⟨_, lift_mem hV.1 hp one_ne_zero hfp, ?_⟩
      simpa only [lin_lift, head, Int.cast_zero, zero_mul, zero_add] using
        (sub_ne_zero.mp hp' : lin (Fin.tail a) p.1 ≠ c)
    · obtain ⟨p,hp,hfp,hp'⟩ := paired_nonzero_on_open hV.1 hV.2.1 hf hn A
        ((Poly.x (Sum.inr (0 : Fin 1))).sub (Poly.c c))
        (hm'.imp (fun p ⟨hp,h⟩ => ⟨hp, sub_ne_zero.mpr h⟩))
      refine ⟨_, lift_mem hV.1 hp one_ne_zero hfp, ?_⟩
      simpa only [chi_lift, head, zpow_zero, one_mul] using
        (sub_ne_zero.mp hp' : chi (Fin.tail a) p.2 ≠ c)
  · obtain ⟨p,hp,hfp⟩ := hn
    have m1 := lift_mem hV.1 hp (one_ne_zero : (1:ℂ) ≠ 0) hfp
    have m2 := lift_mem hV.1 hp (by norm_num : (2:ℂ) ≠ 0) hfp
    constructor
    · by_contra! h
      have eq := (h _ m2).trans (h _ m1).symm
      rw [lin_lift, lin_lift] at eq
      have zero : (a 0 : ℂ) = 0 := by linear_combination eq
      exact head (by exact_mod_cast zero)
    · by_contra! h
      have eq := (h _ m2).trans (h _ m1).symm
      rw [chi_lift, chi_lift, one_mul, mul_zpow, mul_assoc] at eq
      have tail_nz : chi (Fin.tail a) p.2 ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun j _ => zpow_ne_zero _ (hV.1.1 p hp j))
      have factor := mul_ne_zero (zpow_ne_zero (a 0) hfp) tail_nz
      have power : (2 : ℂ) ^ a 0 = 1 :=
        mul_right_cancel₀ factor (eq.trans (one_mul _).symm)
      have real_power : (2 : ℝ) ^ a 0 = 1 := by
        simpa [Complex.norm_zpow] using congrArg (fun z : ℂ => ‖z‖) power
      exact head ((zpow_eq_one_iff_right₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mp real_power)

end EAC.CurveLift
end
end
