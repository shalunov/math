module
public import StrictConeBase14

@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W : Set (Point n)}

theorem tropical_tie {J : Type} [Fintype J] [Nonempty J]
    {w : Fin n → ℝ} (hw : w ∈ Trop W) (a : J → Row n)
    (ha : Function.Injective a) (c : J → ℂ) (hn : ∀ i, c i ≠ 0)
    (rel : ∀ p ∈ W, ∑ i, c i * chi (a i) p.2 = 0) :
    ∃ i j : J, i ≠ j ∧ wt (a i) w = wt (a j) w := by
  classical
  let e := (Fintype.equivFin J).symm
  have hs (p : Point n) (hp : p ∈ W) :
      ∑ l, c (e l) * chi (a (e l)) p.2 = 0 :=
    (e.sum_comp (fun i => c i * chi (a i) p.2)).trans (rel p hp)
  have al := hw _ (a ∘ e) (ha.comp e.injective) (c ∘ e) (fun i => hn _) hs
  obtain ⟨i,_,hi⟩ := (Finset.univ : Finset J).exists_max_image
    (fun i => wt (a i) w) Finset.univ_nonempty
  obtain ⟨l,hl,hle⟩ := al (e.symm i)
  refine ⟨i,e l,?_, le_antisymm ?_ (hi _ (Finset.mem_univ _))⟩
  · intro h
    exact hl (by rw [h]; simp)
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hle

private def birow (i j : Fin n) (m : Fin 2 →₀ ℕ) : Row n :=
  fun l => (if i = l then (m 0 : ℤ) else 0) + (if j = l then (m 1 : ℤ) else 0)

private theorem birow_inj {i j : Fin n} (hij : i ≠ j) : Function.Injective (birow i j) := by
  intro a b e
  have h0 := congrFun e i
  have h1 := congrFun e j
  simp [birow,hij,hij.symm] at h0 h1
  ext k
  fin_cases k <;> assumption

private theorem chi_birow (i j : Fin n) (m : Fin 2 →₀ ℕ) (y : Vec n) (hy : Torus y) :
    chi (birow i j m) y = y i ^ m 0 * y j ^ m 1 := by
  classical
  simp only [chi,birow,zpow_add₀ (hy _),Finset.prod_mul_distrib]
  have fact (r : Fin n) (m : ℕ) : (∏ l, y l ^ (if r = l then (m : ℤ) else 0)) = y r ^ m := by
    rw [Finset.prod_eq_single r]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  rw [fact,fact]

private theorem wt_birow (i j : Fin n) (m : Fin 2 →₀ ℕ) (w : Fin n → ℝ) :
    wt (birow i j m) w = (m 0 : ℝ) * w i + (m 1 : ℝ) * w j := by
  classical
  simp only [wt,birow,Int.cast_add,add_mul,Finset.sum_add_distrib]
  have fact (r : Fin n) (m : ℕ) :
      (∑ l, ((if r = l then (m : ℤ) else 0 : ℤ) : ℝ) * w l) = (m : ℝ) * w r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  rw [fact,fact]

/-- A single bivariate eliminant bounds all normalized tropical slopes in
these two coordinates by a fixed finite set of rational ratios. -/
theorem tropical_slopes {i j : Fin n} (hij : i ≠ j) (hc : ClosedG W)
    {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0)
    (eq : ∀ p ∈ W, eval ![p.2 i,p.2 j] P = 0) :
    ∃ B : Finset ℚ, ∀ w ∈ Trop W, w i ≠ 0 → ∃ b ∈ B, w j = (b:ℝ) * w i := by
  classical
  let J := ↥P.support
  have : Nonempty J := (MvPolynomial.support_nonempty.mpr hP).to_subtype
  let s (a b : J) : ℚ := ((b.val 0 : ℚ) - a.val 0) / ((a.val 1 : ℚ) - b.val 1)
  let B := (Finset.univ : Finset (J × J)).image fun z => s z.1 z.2
  refine ⟨B,?_⟩
  intro w hw hwi
  have eq' (p : Point n) (hp : p ∈ W) :
      ∑ a : J, P.coeff a.val * chi (birow i j a.val) p.2 = 0 := by
    simp_rw [chi_birow i j _ _ (hc.1 p hp)]
    rw [Finset.sum_coe_sort P.support (fun a => P.coeff a * (p.2 i ^ a 0 * p.2 j ^ a 1))]
    have he := eq p hp
    rw [MvPolynomial.eval_eq'] at he
    simpa [Fin.prod_univ_two] using he
  obtain ⟨a,b,hab,ht⟩ := tropical_tie hw (fun a : J => birow i j a.val)
    ((birow_inj hij).comp Subtype.val_injective)
    (fun a => P.coeff a.val) (fun a => mem_support_iff.mp a.property) eq'
  simp only [wt_birow] at ht
  have dy : (a.val 1 : ℝ) - b.val 1 ≠ 0 := by
    intro h
    have e1 : a.val 1 = b.val 1 := by exact_mod_cast sub_eq_zero.mp h
    rw [e1] at ht
    have h0 : (a.val 0 : ℝ) * w i = (b.val 0 : ℝ) * w i := add_right_cancel ht
    have e0 : a.val 0 = b.val 0 := by exact_mod_cast (mul_right_cancel₀ hwi h0)
    apply hab
    apply Subtype.ext
    ext k
    fin_cases k <;> assumption
  refine ⟨s a b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩,?_⟩
  change w j = (((b.val 0 : ℚ) - a.val 0) / ((a.val 1 : ℚ) - b.val 1) : ℚ) * w i
  push_cast
  field_simp
  linarith

theorem curve_slopes (hc : ClosedG W) (hd : ¬ AtLeast W Prod.snd 2)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ B : Finset ℚ, ∀ w ∈ Trop W, w i ≠ 0 → ∃ b ∈ B, w j = (b:ℝ) * w i := by
  let e : Fin 2 ↪ Fin n := ⟨StrictInitial.axes i j,by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [StrictInitial.axes]⟩
  have hn : ¬ Dominant W (fun p l => p.2 (e l)) := fun h => hd ⟨e,h⟩
  unfold Dominant at hn
  push Not at hn
  obtain ⟨f,hf,hzero,x,hnx⟩ := hn
  obtain ⟨P,hP⟩ := as_polynomial hf
  apply tropical_slopes hij hc (P := P) (fun ep => hnx (by rw [hP,ep,map_zero]))
  intro p hp
  rw [← hP]
  have ef : (fun l => p.2 (e l)) = ![p.2 i,p.2 j] := by
    funext l; fin_cases l <;> rfl
  exact ef ▸ hzero p hp

end EAC.ResultI.StrictCone
end
