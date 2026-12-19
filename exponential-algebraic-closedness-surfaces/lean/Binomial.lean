module
public import Direction
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra Cardinal
namespace EAC.ResultI.Count
variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
    {E : Type} [Field E] [Algebra ℂ E]

/-- Preserving all variables but one under specialization leaves room
for only one irreducible equation, even over the additive function field. -/
theorem only_factor (hq : Generic V q) (hc : AddDim V 1) (hp : Prime F)
    (j : fiberRing q →ₐ[ℂ] E) (hj : Function.Injective j)
    (g : fiberRing q →ₐ[ℂ] E) (l : Fin n)
    (hy : ∀ i, i ≠ l → g (X i) = j (X i)) (ha : ∀ t, g (C t) = j (C t))
    (hz : g F = 0) : ∀ Q, g Q = 0 → F ∣ Q := by
  classical
  obtain ⟨u,hu⟩ := hc.1
  let r := fun i => addValue q (u i)
  have hr : AlgebraicIndependent ℂ r := by
    apply AlgebraicIndependent.of_comp (functionField q).val
    exact ind_coords hq (s := u.trans (Function.Embedding.inl ..)) hu
  let I := {i : Fin n // i ≠ l}
  let y : I ⊕ Fin 1 → fiberRing q :=
    Sum.elim (X ∘ (Subtype.val : I → Fin n)) ((algebraMap (functionField q) _) ∘ r)
  have hi : AlgebraicIndependent ℂ y :=
    hr.sumElim_comp ((algebraicIndependent_X (Fin n) (functionField q)).comp
      (Subtype.val : I → Fin n) Subtype.val_injective)
  have e : g ∘ y = j ∘ y := by
    funext i
    cases i with
    | inl i => exact hy i i.property
    | inr i => exact ha _
  have he : AlgebraicIndependent ℂ (g ∘ y) := e.symm ▸ hi.map' hj
  have hcard : Fintype.card I = n-1 := by
    unfold I
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = l)]
    simp
  let b : Fin n ≃ I ⊕ Fin 1 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,hcard,Fintype.card_fin,Fintype.card_fin]; have := l.isLt; omega)
  have ht : trdeg ℂ (fiberRing q) ≤ (n : Cardinal)+1 := by
    rw [← trdeg_add_eq ℂ (functionField q),MvPolynomial.trdeg_of_isDomain,lift_id,mk_fin,
      degree_one hq hc,add_comm]
  obtain ⟨P,hP,h⟩ := single_equation g (y ∘ b) (he.comp b b.injective) ht
    (fun h => hp.ne_zero (h (hz.trans (map_zero g).symm)))
  exact fun Q hQ => dvd_trans (hP.irreducible.dvd_symm hp.irreducible ((h _).mp hz)) ((h _).mp hQ)

theorem mon_image (c : functionField q →ₐ[ℂ] E) (y : Fin n → E)
    (i : ExpIndex n) : aevalTower c y (monomial i 1) = mon y i := by
  change eval₂Hom c.toRingHom y (monomial i 1) = _
  rw [eval₂Hom_monomial,map_one,one_mul,mon_eq]
  rfl

theorem one_direction (hq : Generic V q) (hc : AddDim V 1) (hp : Prime F)
    (hchar : noCharacter (q := q) F)
    (x : Vec n) {i j : ExpIndex n} (l : Fin n) (hl : row i j l ≠ 0)
    (h : ∀ (E : Type) [Field E] [Algebra ℂ E] (c : functionField q →ₐ[ℂ] E)
      (z : Fin n → E), (∀ k, z k ≠ 0) →
      aevalTower c (fun k => algebraMap ℂ E (expo x k) * ruling (row i j) l z k) F = 0) :
    False := by
  obtain ⟨L,t,a,ha,J,hJ⟩ := generic_field (fiberRing q)
  let c := J.comp (IsScalarTower.toAlgHom ℂ (functionField q) (fiberRing q))
  have hv (k) : J (X k) ≠ 0 :=
    fun he => X_ne_zero k (hJ (he.trans (map_zero _).symm))
  obtain ⟨z,hz,hje⟩ := ruled_variables x _ hv (algebraMap ℂ L) _ l hl
  let v := ruling (row i j) l z
  let y (k) := algebraMap ℂ L (expo x k) * v k
  let g := aevalTower c y
  have hk := only_factor hq hc hp J hJ g l
    (fun k hk => (aevalTower_X c y k).trans (hje k hk))
    (fun b => aevalTower_C c y b) (h L c z hz)
  have vm : mon v i = mon v j := ruling_eq (fun _ => mul_comm _ _) z hz
  have my (u) : mon y u = algebraMap ℂ L (mon (expo x) u) * mon v u := by
    rw [show y = (fun k => algebraMap ℂ L (expo x k) * v k) from rfl,mon_mul]
    simp [mon,map_prod]
  have ne : i ≠ j := by rintro rfl; simp [row] at hl
  have hn : mon (expo x) j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (expo_torus x k)
  apply hchar i j ne (mon (expo x) i / mon (expo x) j)
  apply hk
  unfold g
  rw [map_sub,map_mul,mon_image,mon_image,aevalTower_C,c.commutes,my,my,vm,← mul_assoc,
    ← map_mul,div_mul_cancel₀ _ hn,sub_self]
end EAC.ResultI.Count
end
