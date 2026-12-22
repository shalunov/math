module
public import StrictDiscriminant14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n : ℕ}

def baseHeight : Vec 3 ≃ₗ[ℂ] (Vec 2 × ℂ) where
  toFun z := (Fin.tail z,z 0)
  invFun y := Fin.cons y.2 y.1
  left_inv z := Fin.cons_self_tail z
  right_inv y := by ext i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complete_rows {A : Rows 2 3} (hi : Indep A) :
    ∃ e : Vec 3 ≃L[ℂ] (Vec 2 × ℂ), ∀ z, (e z).1 = addMap A z := by
  classical
  let F := integralRows A
  have surj : Function.Surjective F := by
    intro x; obtain ⟨z,hz⟩ := hi x; exact ⟨z,(integralRows_apply A z).trans hz⟩
  have HK : F.ker ≠ ⊥ := by
    intro he
    have hh := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp at hh
  obtain ⟨v,hv,hn⟩ := F.ker.ne_bot_iff.mp HK
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! he; exact hn (funext he)
  let G := F.prod (LinearMap.proj j : Vec 3 →ₗ[ℂ] ℂ)
  have hf : F v = 0 := hv
  have hs : Function.Surjective G := by
    rintro ⟨x,t⟩
    obtain ⟨y,hy⟩ := surj x
    refine ⟨y + ((t-y j)/(v j)) • v,Prod.ext ?_ ?_⟩
    · change F (y + _ • v) = x
      simp [hy,hf]
    · change y j + ((t-y j)/v j) * v j = t
      field_simp; ring
  have hd : finrank ℂ (Vec 3) = finrank ℂ (Vec 2 × ℂ) := by simp
  let e := LinearEquiv.ofBijective G ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩
  exact ⟨e.toContinuousLinearEquiv,fun z => integralRows_apply A z⟩

theorem prime_linear_image {X : Set (Vec n)} (hp : ClosedPrime X) (l : Vec n ≃ₗ[ℂ] Vec n) :
    ClosedPrime (l '' X) := by
  let coord (f : Vec n →ₗ[ℂ] Vec n) (j : Fin n) := (LinearMap.proj j).comp f
  have pol (f : Vec n →ₗ[ℂ] Vec n) (j : Fin n) : Poly (fun x => f x j) := poly_linear (coord f j)
  refine ⟨hp.1.image l,?_,?_⟩
  · intro z hz
    refine ⟨l.symm z,hp.2.1 _ ?_,l.apply_symm_apply _⟩
    intro f hf he
    exact hz _ (hf.comp l.symm (pol l.symm.toLinearMap)) (by
      rintro _ ⟨x,hx,rfl⟩
      simpa using he x hx)
  · intro f g hf hg he
    have h := hp.2.2 _ _ (hf.comp l (pol l.toLinearMap)) (hg.comp l (pol l.toLinearMap))
      (fun x hx => he _ ⟨x,hx,rfl⟩)
    exact h.imp (fun H _ ⟨x,hx,e⟩ => e ▸ H x hx) (fun H _ ⟨x,hx,e⟩ => e ▸ H x hx)

open MvPolynomial in
theorem vertical_equation {V : Set (Point 3)} {X : Set (Vec 3)} (hx : InitialComponent V X)
    {A : Rows 2 3} (hi : Indep A) (dom : Dominant X (addMap A)) :
    ∃ e : Vec 3 ≃L[ℂ] (Vec 2 × ℂ), (∀ x, (e x).1 = addMap A x) ∧
      ∃ P : MvPolynomial (Fin 3) ℂ, Prime P ∧
        ∀ z, eval (Fin.cons z.2 z.1) P = 0 ↔ e.symm z ∈ X := by
  obtain ⟨e,he⟩ := complete_rows hi
  let l := e.toLinearEquiv.trans baseHeight.symm
  let Y := l '' X
  have hp : ClosedPrime Y := prime_linear_image hx.2.1 l
  have low : AtLeast Y id 2 := by
    refine ⟨Fin.succEmb 2,?_⟩
    intro f hf hz y
    apply dom f hf _ y
    intro x hX
    have h := hz _ (show l x ∈ Y from ⟨x,hX,rfl⟩)
    change f ((e x).1) = 0 at h
    rwa [he] at h
  have high : ¬ AtLeast Y id 3 := by
    intro hy
    have eq := full_initial hp hy
    have eqX : X = univ := Set.eq_univ_of_forall fun x => by
      obtain ⟨z,hz,he⟩ := (eq ▸ Set.mem_univ (l x) : l x ∈ Y)
      exact l.injective he ▸ hz
    apply hx.2.2.2.2.1
    refine ⟨Function.Embedding.refl _,fun f _ h y => h y (eqX ▸ mem_univ _)⟩
  obtain ⟨P,hP,_,defn⟩ := prime_equation_three hp low high
  refine ⟨e,he,P,hP,fun z => (defn (Fin.cons z.2 z.1)).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,hx',eq⟩
    change l x = baseHeight.symm z at eq
    have hh : e x = z := baseHeight.symm.injective eq
    exact (e.injective ((e.apply_symm_apply z).trans hh.symm)).symm ▸ hx'
  · intro hz
    exact ⟨e.symm z,hz,congrArg baseHeight.symm (e.apply_symm_apply z)⟩

end EAC.ResultI.StrictCone
end
