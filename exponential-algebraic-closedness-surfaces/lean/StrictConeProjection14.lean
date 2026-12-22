module
public import StrictTropWeight14

@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)}

private theorem common {J : Type} (hX : ClosedPrime X) (g : J → Vec n → ℂ)
    (hg : ∀ j, Poly (g j)) (nz : ∀ j, ∃ x ∈ X, g j x ≠ 0) (S : Finset J) :
    ∃ x ∈ X, ∀ j ∈ S, g j x ≠ 0 := by
  classical
  suffices hp : ∃ x ∈ X, ∏ j ∈ S, g j x ≠ 0 by
    obtain ⟨x,hx,hn⟩ := hp
    exact ⟨x,hx,(Finset.prod_ne_zero_iff.mp hn)⟩
  induction S using Finset.induction_on with
  | empty => obtain ⟨x,hx⟩ := hX.1; exact ⟨x,hx,by simp⟩
  | insert j S hj ih =>
    by_contra! he
    have hv := hX.2.2 (g j) (fun x => ∏ k ∈ S, g k x) (hg j) (Poly.finprod S g hg)
      (fun x hx => by simpa only [Finset.prod_insert hj] using he x hx)
    obtain ⟨x,hx,hn⟩ := nz j
    obtain ⟨y,hy,hyn⟩ := ih
    exact hv.elim (fun h => hn (h x hx)) (fun h => hyn (h y hy))

private def rowsMap (A : Rows 2 n) : Vec n →ₗ[ℂ] Vec 2 where
  toFun := addMap A
  map_add' x y := by
    funext i
    simp [addMap,lin,mul_add,Finset.sum_add_distrib]
  map_smul' t x := by
    funext i
    simp [addMap,lin,Finset.mul_sum,mul_left_comm]

private def lineForm (b : Option ℂ) : Vec 2 →ₗ[ℂ] ℂ where
  toFun z := b.elim (z 0) (fun q => z 1 - q * z 0)
  map_add' u v := by cases b <;> simp [mul_add] <;> ring
  map_smul' t v := by cases b <;> simp <;> ring

private theorem lin_poly (A : Rows 2 n) (i : Fin 2) : Poly (fun x => addMap A x i) :=
  Poly.finsum Finset.univ _ (fun j => (Poly.c ((A i j):ℂ)).mul (Poly.x j))

theorem no_curve_projection (xprime : ClosedPrime X)
    (cone : ∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → t • x ∈ X)
    (span : Submodule.span ℂ X = ⊤) {A : Rows 2 n} (hi : Indep A) :
    Dominant X (addMap A) := by
  classical
  let Y := addMap A '' X
  have cn : ∀ y ∈ Y, ∀ t : ℂ, t ≠ 0 → t • y ∈ Y := by
    rintro _ ⟨x,hx,rfl⟩ t ht
    exact ⟨t • x,cone x hx t ht,(rowsMap A).map_smul t x⟩
  by_contra hdom
  have low : ¬ AtLeast Y id 2 := by
    rintro ⟨s,hs⟩
    let e := Equiv.ofBijective s ⟨s.injective,Finite.surjective_of_injective s.injective⟩
    apply hdom
    intro f hf hzero z
    have h := hs _ (hf.comp (fun y i => y (e.symm i)) (fun _ => Poly.x _)) (by
      rintro _ ⟨x,hx,rfl⟩
      change f (fun i => addMap A x (e (e.symm i))) = 0
      simpa using hzero x hx) (fun i => z (e i))
    simpa using h
  have ht := StrictInitial.finite_chart cn low 0
  let B := (fun y : Vec 2 => y 1) '' StrictInitial.chart Y 0
  have hf : B.Finite := ht.image _
  let J := insert (none : Option ℂ) (hf.toFinset.image some)
  let g (j : Option ℂ) := (lineForm j).comp (rowsMap A)
  have gp (j : Option ℂ) : Poly (fun x => g j x) := by
    cases j with
    | none => exact lin_poly A 0
    | some v => exact (lin_poly A 1).sub ((Poly.c v).mul (lin_poly A 0))
  have gn (j : Option ℂ) : ∃ x ∈ X, g j x ≠ 0 := by
    by_contra! hn
    have hle : Submodule.span ℂ X ≤ (g j).ker :=
      Submodule.span_le.mpr (fun x hx => hn x hx)
    rw [span] at hle
    obtain ⟨y,hy⟩ := hi (j.elim (![1,0]) fun _ => ![0,1])
    have hh : lineForm j (addMap A y) = 0 := hle (Submodule.mem_top (R := ℂ) (x := y))
    rw [hy] at hh
    cases j <;> simpa [lineForm] using hh
  obtain ⟨x,hx,havoid⟩ := common xprime (fun j x => g j x) gp gn J
  let y := addMap A x
  have hy : y ∈ Y := ⟨x,hx,rfl⟩
  have h0 : y 0 ≠ 0 := havoid none (Finset.mem_insert_self ..)
  let z := (y 0)⁻¹ • y
  have hz : z ∈ StrictInitial.chart Y 0 :=
    ⟨cn _ hy _ (inv_ne_zero h0),inv_mul_cancel₀ h0⟩
  have hzB : z 1 ∈ B := ⟨z,hz,rfl⟩
  apply havoid (some (z 1)) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨_,hf.mem_toFinset.mpr hzB,rfl⟩))
  change y 1 - ((y 0)⁻¹ * y 1) * y 0 = 0
  field_simp <;> ring

/-- Full GoodDirection in the first positive-dimensional toric case whenever
the ordinary additive component spans the ambient space. This does not assume
a useful tropical ray or a good projection. -/
theorem goodCone_three_nonplanar {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (w : FiberModel V R W) (x : InitialComponent V X) (span : Submodule.span ℂ X = ⊤) :
    GoodDirection W X := by
  obtain ⟨v,_,A,ha,hflat,_⟩ := fiber_regular_direction w
  exact ⟨A,ha,no_curve_projection x.2.1 x.2.2.2.2.2 span ha,⟨v,hflat⟩⟩

end EAC.ResultI.StrictCone
end
