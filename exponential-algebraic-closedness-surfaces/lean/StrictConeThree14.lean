module
public import StrictTransverse14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n : ℕ}

/-- Any two integral directions in dimension three have a nonzero common
integral normal. Nullity is computed over the rationals before clearing
all denominators simultaneously. -/
theorem two_integral_normal (b c : Row 3) : ∃ a : Row 3, a ≠ 0 ∧
    (∑ i, a i * b i) = 0 ∧ (∑ i, a i * c i) = 0 := by
  classical
  let B : Fin 2 → Row 3 := ![b,c]
  let F : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    LinearMap.pi fun j => ∑ i, (B j i : ℚ) • (LinearMap.proj i : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
  have HK : F.ker ≠ ⊥ := by
    intro eq
    have H := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq)
    simp at H
  obtain ⟨q,hq,hne⟩ := F.ker.ne_bot_iff.mp HK
  have z (j : Fin 2) : (∑ i, (B j i : ℚ) * q i) = 0 := by
    simpa [F,LinearMap.sum_apply] using congrFun (show F q = 0 from hq) j
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose a ha using h
  have hden : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : ((d:ℤ):ℚ) ≠ 0 := by exact_mod_cast hden
  have he (i) : (a i : ℚ) = ((d:ℤ):ℚ) * q i := by simpa [zsmul_eq_mul] using ha i
  have H (j : Fin 2) : (∑ i, a i * B j i) = 0 := by
    have Hq : (∑ i, (a i : ℚ) * (B j i : ℚ)) = 0 := calc
      _ = (d:ℤ) * ∑ i, (B j i : ℚ) * q i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [he i]; ring)
      _ = 0 := by rw [z j,mul_zero]
    exact_mod_cast Hq
  refine ⟨a,?_,H 0,H 1⟩
  intro e
  apply hne
  funext i
  have hh := he i
  rw [e] at hh
  simpa [hn] using hh.symm

theorem normals_of_weights {W : Set (Point 3)} (hc : ClosedG W) (hd : ¬AtLeast W Prod.snd 2)
    {u v : Fin 3 → ℝ} (hu : u ∈ Trop W) (hv : v ∈ Trop W) (h0 : u ≠ 0) (h1 : v ≠ 0) :
    ∃ a : Row 3, a ≠ 0 ∧ wt a u = 0 ∧ wt a v = 0 := by
  obtain ⟨b,s,_,hb⟩ := integral_weight hc hd hu h0
  obtain ⟨c,t,_,hc⟩ := integral_weight hc hd hv h1
  obtain ⟨a,ha,hab,hac⟩ := two_integral_normal b c
  have calcR (q : Row 3) (z : Fin 3 → ℝ) (k : ℝ) (hz : ∀ i, z i = k * (q i:ℝ))
      (eq : (∑ i, a i * q i) = 0) : wt a z = 0 := by
    have H : (∑ i, (a i:ℝ) * (q i:ℝ)) = 0 := by exact_mod_cast eq
    calc
      _ = k * ∑ i, (a i:ℝ) * (q i:ℝ) := by
        rw [wt,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hz i]; ring
      _ = 0 := by rw [H,mul_zero]
  exact ⟨a,ha,calcR b u s hb hab,calcR c v t hc hac⟩

theorem lift_indep {u v : Fin n → ℝ} (h0 : u ≠ 0) (hv : ¬∃ t : ℝ, v = t • u) :
    LinearIndependent ℂ ![liftWeight v,liftWeight u] := by
  rw [linearIndependent_fin2]
  constructor
  · intro e
    apply h0
    funext i
    have h' : ((u i:ℝ):ℂ) = 0 := congrFun e i
    exact_mod_cast h'
  · intro a he
    refine hv ⟨a.re,funext fun i => ?_⟩
    have hh := congrArg Complex.re (congrFun he i)
    simpa [liftWeight,Complex.mul_re] using hh.symm

theorem singleton_indep {a : Row n} (ha : a ≠ 0) : Indep (fun _ : Fin 1 => a) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! h; exact ha (funext h)
  have he : (a i : ℂ) ≠ 0 := by exact_mod_cast hi
  intro y
  refine ⟨Pi.single i (y 0 / (a i : ℂ)),funext fun j => ?_⟩
  change (∑ l, (a l : ℂ) * (Pi.single i (y 0/(a i : ℂ)) : Vec n) l) = y j
  rw [Finset.sum_eq_single i]
  · simp [Subsingleton.elim j 0]; field_simp
  · intro l _ e; simp [Pi.single_eq_of_ne e]
  · simp

/-- A single integer equation cannot annihilate the entire additive cone
and the entire tropical toric curve in the proper-rank fibre test. -/
theorem no_joint_hyperplane {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) (test : FiberTest W X) {a : Row 3} (ha : a ≠ 0)
    (hx : ∀ x ∈ X, lin a x = 0) (ht : ∀ w ∈ Trop W, wt a w = 0) : False := by
  let A : Rows 1 3 := fun _ => a
  obtain ⟨c,hc⟩ := (constant_iff_trop_annihilator h.closed h.irred h.codim.2 a).mpr ht
  rcases test 1 (by decide) (by decide) A (singleton_indep ha) with ⟨H,_⟩|H
  · exact const_not_one (F := addMap A) (c := 0) (fun x hX => funext fun _ => hx x hX) H
  · exact const_not_one (F := fun p : Point 3 => monMap A p.2) (c := fun _ => c)
      (fun p hp => funext fun _ => hc p hp) H

/-- The complete good-cone implication in dimension three, including
additive cones contained in a complex plane. No independent tropical
spanning or general-position assumption is needed. -/
theorem goodCone_three {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) (hx : InitialComponent V X) (test : FiberTest W X) :
    GoodDirection W X := by
  classical
  let H := Submodule.span ℂ X
  by_cases full : H = ⊤
  · exact goodCone_three_nonplanar h hx full
  by_contra ng
  have allIn (z : Fin 3 → ℝ) (hz : z ∈ Trop W) : liftWeight z ∈ H :=
    by_contra fun hn => ng (good_outside h hx hz hn)
  obtain ⟨u,hu,hn,v,hv,hv'⟩ := two_curve_weights h
  have vn : v ≠ 0 := by rintro rfl; exact hv' ⟨0,(zero_smul ℝ u).symm⟩
  obtain ⟨a,ha,au,av⟩ := normals_of_weights h.closed h.codim.2 hu hv hn vn
  let b : Fin 2 → Vec 3 := ![liftWeight v,liftWeight u]
  let S := Submodule.span ℂ (range b)
  have sH : S ≤ H := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact allIn v hv
    · exact allIn u hu)
  have hh : finrank ℂ H < 3 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr full)
    simpa using hlt
  have e : S = H := Submodule.eq_of_le_of_finrank_le sH (by
    have hs : finrank ℂ S = 2 := by simpa [S,b] using finrank_span_eq_card (lift_indep hn hv')
    omega)
  let L : Vec 3 →ₗ[ℂ] ℂ := (LinearMap.proj (0 : Fin 1)).comp (integralRows (fun _ : Fin 1 => a))
  have app (x : Vec 3) : L x = lin a x := by
    change (integralRows (fun _ : Fin 1 => a) x) 0 = _
    exact congrFun (integralRows_apply (fun _ : Fin 1 => a) x) 0
  have vanish : H ≤ L.ker := by
    rw [← e]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (b i) = 0
    rw [app]
    fin_cases i
    · simp [b,lin_liftWeight,av]
    · simp [b,lin_liftWeight,au]
  apply no_joint_hyperplane h test ha
  · intro x hx'
    exact (app x).symm.trans (vanish (Submodule.subset_span hx'))
  · intro z hz
    have he : (wt a z : ℂ) = 0 :=
      (lin_liftWeight a z).symm.trans ((app _).symm.trans (vanish (allIn z hz)))
    exact_mod_cast he

end EAC.ResultI.StrictCone
end
